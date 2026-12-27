import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 37935634227203)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 4276485)))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 12645390409731) (leaf 21441483431939)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13745036271623) (leaf 13745036271621)) (.fork (leaf 18143619719177) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 42334217674757) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (leaf 43433863553039) (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463))) (.fork (leaf 4260111) (.fork (leaf 44532435656719) (leaf 673482905652448238364382035976))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)))) (.fork (.fork (leaf 673463561658670717739598970888) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 46732801122309) (leaf 31339638366229))) (.fork (leaf 48933971894293) (.fork (leaf 47830836387863) (leaf 30238247673863))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 688339999733990172990103502854) (.fork (leaf 4210967) (leaf 4325655)))) (.fork (.fork (leaf 48930482233365) (leaf 31337759285257)) (.fork (leaf 48929945329673) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 28] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 44] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 66526426636313)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4276505) (leaf 4325657))) (.fork (leaf 4342041) (.fork (leaf 4374809) (leaf 85214097530891))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 28, 44, 60] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 51129237069845) (.fork (leaf 703197093815532109814848192524) (leaf 52229017165851))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 17044242358287) (leaf 708149458509379421723259224078)) (.fork (leaf 4210975) (.fork (leaf 18144022437905) (leaf 18143888220177)))) (.fork (.fork (leaf 53328528744465) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078338053))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 727958917284696616160911966214) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4309287) (leaf 4358439)))) (.fork (.fork (leaf 4374823) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 95111044505643) (leaf 95110776053797))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111044505613) (leaf 95115071070253)))) (.fork (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477))) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4358445)) (.fork (leaf 61026049810447) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4210991) (leaf 4292911)) (.fork (leaf 4358447) (.fork (leaf 4374831) (leaf 26941189365777)))) (.fork (.fork (leaf 62125695688749) (.fork (leaf 62125695672337) (leaf 63225610018867))) (.fork (leaf 757673105447744466510940487698) (.fork (leaf 31339772813363) (leaf 4210995))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4374835) (leaf 33538930286643)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)))) (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625468075538427215415115796)) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 66528305684533) (leaf 4227381))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243765) (leaf 4358453)) (.fork (leaf 65424633258007) (.fork (leaf 31339772813337) (leaf 66524279136309)))) (.fork (.fork (leaf 66524279136281) (.fork (leaf 66524279119897) (leaf 67623924949019))) (.fork (leaf 33539064504365) (.fork (leaf 33538661785629) (leaf 68723570810925))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68723570745373) (leaf 69823216705583)) (.fork (leaf 69823216672815) (.fork (leaf 69823216607263) (leaf 4399639)))) (.fork (.fork (leaf 54430456635395) (leaf 54430859288579)) (.fork (leaf 46734412128261) (.fork (leaf 802244386511814691661852196868) (leaf 802244386511778662864833232900))))) (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 51132995575877)) (.fork (leaf 4227397) (.fork (leaf 4342085) (leaf 4391237)))) (.fork (.fork (leaf 817101480593356630685620125706) (leaf 817101480593356629586108497930)) (.fork (leaf 44535523156043) (.fork (leaf 4211019) (leaf 4292939)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342091) (leaf 4391243)) (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)))) (.fork (.fork (leaf 822053845287149898848545570828) (leaf 4227405)) (.fork (leaf 4342093) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 62129856716879) (leaf 69826438225999)))) (.fork (.fork (leaf 4211023) (.fork (leaf 62127843434573) (leaf 44535523155985))) (.fork (leaf 62127843434513) (.fork (leaf 62127843418129) (leaf 62128917192721))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 63227757764691) (leaf 51133398294611)) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062539150880236142612) (leaf 66528305946709)))) (.fork (.fork (leaf 4342101) (leaf 47834326425623)) (.fork (leaf 66528440164439) (.fork (leaf 66526426882133) (leaf 48934106603545))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 45, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865689)) (.fork (leaf 66526963769369) (.fork (leaf 51133398278171) (leaf 51133398212635)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626072629275) (leaf 68725718605909))) (.fork (leaf 68725718605901) (.fork (leaf 68725718556749) (leaf 68725718556701))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68725718491165) (leaf 861672762837928402911926779932)) (.fork (leaf 861672762837928402911926845468) (.fork (leaf 861672761804897222335639683100) (leaf 861672762837928402911926845516)))) (.fork (.fork (leaf 4342109) (leaf 69825364451415)) (.fork (leaf 69825364418591) (.fork (leaf 4366867) (leaf 124801751228515))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 57731139264581))) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 61029942616163) (leaf 57731273482279))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 65427854876711) (leaf 66528037642343)) (.fork (leaf 66528037642341) (.fork (leaf 891386950410702958152473182248) (leaf 70926621089897)))) (.fork (.fork (leaf 4358505) (leaf 61030076801099)) (.fork (leaf 67627146567755) (.fork (leaf 62129722712109) (leaf 62129722662957))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792233005) (.fork (leaf 69826572574827) (leaf 62129856929871)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 69826572574799) (leaf 69826572574767))) (.fork (leaf 62129856700463) (.fork (leaf 69826438324271) (leaf 69826438094895))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70927023743087) (leaf 70926084202601)) (.fork (leaf 70926084186193) (.fork (leaf 70926084153425) (leaf 911196409186092209084383756336)))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095)))) (.fork (.fork (leaf 4358513) (.fork (leaf 4391281) (leaf 66528306159669))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329169461)) (.fork (leaf 69827109511283) (.fork (leaf 66528440377431) (leaf 66528440377399)))) (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279095) (leaf 66528440148023))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70927023808631) (leaf 66528440393833)) (.fork (leaf 66528440295481) (.fork (leaf 66528306077785) (leaf 66528306077753)))) (.fork (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))) (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 28] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227449) (leaf 4276601)) (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4391289) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137997233135739) (leaf 137997098901619)) (.fork (leaf 137997098901611) (.fork (leaf 137997233119347) (leaf 137997233119339)))) (.fork (.fork (leaf 137997233119323) (.fork (leaf 137997233119291) (leaf 70927023841403))) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4243837) (leaf 4268551))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827243728959) (leaf 945862961526514563876414799934)) (.fork (leaf 4235779) (.fork (leaf 4292991) (leaf 4325759)))) (.fork (.fork (leaf 4358527) (leaf 70927023841401)) (.fork (leaf 70927023841393) (.fork (leaf 70927023808625) (leaf 70927023743073))))) (.fork (.fork (.fork (leaf 70926889590897) (leaf 107211310260227)) (.fork (leaf 80823165411331) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 97, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 108311090339971)))) (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4473221)) (.fork (leaf 4571525) (.fork (leaf 78624276406403) (leaf 91818415939715))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 109412615250051)))) (.fork (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 110512261111943))) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 110512261111941))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888)) (.fork (leaf 128106594902153) (.fork (leaf 4456841) (leaf 4473225)))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 112711552868493))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 113809185431687) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)))) (.fork (.fork (leaf 985462536780692576485103419406) (.fork (leaf 985452865374135659451705769998) (leaf 131405532487823))) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4505999))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571535) (leaf 88520417992841)) (.fork (leaf 114909770817673) (.fork (leaf 88520417943569) (leaf 97317584773137)))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)) (.fork (leaf 4424081) (.fork (leaf 4506001) (leaf 4571537))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [80, 88, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 117108525670533)))) (.fork (.fork (leaf 1000319630567095617528907464724) (.fork (leaf 1000309959160538700495509815316) (leaf 134704470073493))) (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 4522389))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 90, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 87421577486363) (leaf 120407194820635)) (.fork (leaf 102814740275227) (.fork (leaf 120406926319643) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4571547))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 88521223397525) (leaf 88521223397517)) (.fork (leaf 121506572230805) (.fork (leaf 105014166282395) (leaf 122606352326811)))) (.fork (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 123705863954577))) (.fork (leaf 123708011454623) (.fork (leaf 123705863938193) (leaf 123708011454621))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123708011454609) (leaf 123708011454497)) (.fork (leaf 1030024147065341137164166103072) (.fork (leaf 141302345244833) (leaf 4424097)))) (.fork (.fork (leaf 4489633) (leaf 4571553)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806583574659))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [96, 112, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 125906229502117) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 101717107876007))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 128104447402149) (leaf 128105521225897)) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 4424105) (leaf 4456873))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [88, 92, 116] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 129204361732267)))) (.fork (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181))) (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301)))) (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489645) (leaf 105015105904807)) (.fork (leaf 131404458746023) (.fork (leaf 105015105871919) (leaf 105015105675311)))) (.fork (.fork (leaf 131404458745903) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)) (.fork (leaf 4489647) (.fork (leaf 97318524526761) (leaf 106114751783085)))) (.fork (.fork (leaf 97318524526737) (leaf 106114751766697)) (.fork (leaf 97318390276241) (.fork (leaf 106114751766673) (leaf 102816619602099))))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 101717107974323)) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465668652625655670014004)))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 4424117)) (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 135802102669463)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [92, 75, 123] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105015642841255) (leaf 135802505322663)) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)))) (.fork (.fork (leaf 106115691389111) (leaf 136905775063223)) (.fork (leaf 4407735) (.fork (leaf 106115288719541) (leaf 101717107974313))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115288719529) (leaf 136902151184567)) (.fork (leaf 136901614297257) (.fork (leaf 106115288703145) (leaf 136902151184565)))) (.fork (.fork (leaf 136901614280873) (.fork (leaf 136902151184553) (leaf 138001528610971))) (.fork (leaf 106115557187757) (.fork (leaf 106115557138605) (leaf 106115557073053))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139100905971885)) (.fork (leaf 106115691405495) (.fork (leaf 106115691405487) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (leaf 106115691307167)) (.fork (leaf 106115691421857) (.fork (leaf 106115691389089) (leaf 106115557171361))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)))) (.fork (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 117111478853765))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 125908377247941) (leaf 1119166712108040132263515553860)) (.fork (leaf 1119166712108022117865006071876) (.fork (leaf 114912724066501) (leaf 119311307448517)))) (.fork (.fork (leaf 4473285) (.fork (leaf 4587973) (leaf 118211393167559))) (.fork (leaf 113812943986823) (.fork (leaf 1124119076801887445271303995462) (leaf 122609976598727))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587975) (leaf 119310502125765)) (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 119310502125705)))) (.fork (.fork (leaf 114912455598217) (leaf 128107668906181)) (.fork (leaf 119310502109321) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364040) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (.fork (leaf 4587977) (leaf 120410416455883))) (.fork (leaf 129206509478091) (.fork (leaf 1134023806189564056888371396682) (leaf 1134023806189555049689116655690))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 114912858317003) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4587979)))) (.fork (.fork (leaf 121509793849541) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061)))) (.fork (.fork (leaf 4538829) (.fork (leaf 4587981) (leaf 122609439695047))) (.fork (leaf 113813078204559) (.fork (leaf 131406606491851) (leaf 122609439694991))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 122609439662223) (leaf 1143928535577245169356555534414)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143923699357457876775989264462)))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587983) (leaf 114912858317001)) (.fork (leaf 123709085573325) (.fork (leaf 114912858316945) (leaf 123709085573321)))) (.fork (.fork (leaf 114912858284177) (.fork (leaf 123709085556937) (leaf 114912724066449))) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 1153833264669805403740172337234))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4522451) (leaf 121510330785989)) (.fork (leaf 134705007206597) (.fork (leaf 121510330671253) (leaf 1158785629363652716748094996564)))) (.fork (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1158785629363652716749034913876) (leaf 1163737993836125587323841855574))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1163737994057491022557568221270) (leaf 1163730740281207899548793618518)) (.fork (leaf 1163737994057491022557568614486) (.fork (leaf 123710025179351) (leaf 123709622509781)))) (.fork (.fork (leaf 119311441764553) (.fork (leaf 123709622509769) (leaf 136904298930391))) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 136903762026697))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136904298930377) (leaf 136904298930265)) (.fork (leaf 122610379350171) (.fork (leaf 138003542139035) (leaf 122610245001371)))) (.fork (.fork (leaf 138003676356763) (leaf 138003407790235)) (.fork (leaf 123709890978005) (.fork (leaf 123709890977997) (leaf 139103322218715))))) (.fork (.fork (.fork (leaf 139103053766861) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (leaf 139103053717709)) (.fork (leaf 123710025195735) (.fork (leaf 123710025195727) (leaf 123710025162959)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123710025162911) (leaf 123710025097375)) (.fork (leaf 123710025212065) (.fork (leaf 141302345490649) (leaf 123710025179297)))) (.fork (.fork (leaf 141302345490593) (leaf 141302345474265)) (.fork (leaf 123709890961569) (.fork (leaf 141302345474209) (leaf 141302345441441))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 128, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)))) (.fork (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4456929))) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 129208120270947) (.fork (leaf 127008828317795) (leaf 127008828055651)))) (.fork (.fork (leaf 129207851311203) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4473315) (leaf 4506083))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705812644067) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 4588005) (leaf 131407143526599))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 136904835915977))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 82] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))) (.fork (.fork (leaf 136904835670185) (leaf 138004750229731)) (.fork (leaf 131407411962059) (.fork (leaf 138004481728715) (leaf 129207851638955))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130307900154029) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 131407411798191) (leaf 131407143362735)))) (.fork (.fork (leaf 1223161534459014884902751813742) (.fork (leaf 4489711) (leaf 4588015))) (.fork (leaf 4530727) (.fork (leaf 135806129692899) (leaf 138005152948451))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 139104933028083) (.fork (leaf 136905641320629) (leaf 139104664576213)))) (.fork (.fork (leaf 139104664576181) (leaf 134706483601589)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905641205941) (leaf 139104664461525)) (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 134705544077493)))) (.fork (.fork (leaf 1238016210652010589123188785268) (.fork (leaf 1238015001726190974494014079092) (leaf 141304224751861))) (.fork (leaf 4424181) (.fork (leaf 4473333) (leaf 4522485))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4588021) (leaf 136905775538359)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 136905641238745)))) (.fork (.fork (leaf 141303956185273) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221737177612408))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4497955)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4588025) (leaf 139105067229403))) (.fork (leaf 139105067229371) (.fork (leaf 139105067229307) (leaf 139105067163867))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067163835) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 141304224768245)))) (.fork (.fork (leaf 141304224768221) (leaf 139105067245789)) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4440573) (leaf 4465183))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4522493) (leaf 4555261)) (.fork (leaf 4588029) (.fork (leaf 4432411) (leaf 141304224751841)))) (.fork (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745))) (.fork (leaf 141303419248833) (.fork (leaf 1267728283084220674327277207680) (leaf 4424193))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735)))) (.fork (.fork (leaf 1597507) (.fork (leaf 1613893) (leaf 1630279))) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 32 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 36 (by decide)),⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1794139) (leaf 1810525)))) (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (.fork (leaf 1892455) (leaf 1908841))))) (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (.fork (leaf 2007157) (leaf 2023543)))) (.fork (.fork (leaf 2039929) (leaf 2072701)) (.fork (leaf 2105473) (.fork (leaf 137998441078801) (leaf 99517546799151)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),⟨(Wedge.Fifth.gone h fit 44 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 55 (by decide)),⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 22 25 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138000454344751) (leaf 99517815234611)) (.fork (leaf 117110135758901) (.fork (leaf 138000991215671) (leaf 1204235)))) (.fork (.fork (leaf 1204363) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 1335435) (leaf 11677319179))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(uniqueC h sub rfl (by decide) 24 25 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 25 41 (by decide)),⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(jointC h 4 0 8 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 8 1 (by decide)),(jointC h 4 0 11 0 (by decide))⟩,⟨(jointC h 4 1 11 0 (by decide)),⟨(jointC h 4 1 16 1 (by decide)),(jointC h 4 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12885426187) (leaf 12886040640)))) (.fork (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971))))) :=
  ⟨⟨⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩,⟨(jointC h 4 1 25 0 (by decide)),⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 32 1 (by decide)),⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩⟩,⟨(jointC h 4 0 37 0 (by decide)),⟨(jointC h 4 1 37 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13825564750) (leaf 14227767307)) (.fork (leaf 14228217940) (.fork (leaf 14362435670) (leaf 16644137080)))) (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 10201751576) (.fork (leaf 1204259) (leaf 1335443))))) :=
  ⟨⟨⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 0 41 0 (by decide))⟩,⟨(jointC h 4 1 41 0 (by decide)),⟨(jointC h 4 1 42 0 (by decide)),(jointC h 4 1 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 61 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩,⟨(jointC h 8 1 11 0 (by decide)),⟨(jointC h 8 1 16 0 (by decide)),(jointC h 8 1 16 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12886106176) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422977096) (.fork (leaf 13691412556) (leaf 13825630286))) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16644202616))))) :=
  ⟨⟨⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 31 0 (by decide)),⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 35 0 (by decide)),⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩⟩,⟨(jointC h 8 1 41 0 (by decide)),⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16912638076) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (leaf 105563317338136) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))))) :=
  ⟨⟨⟨(jointC h 8 1 61 0 (by decide)),(jointC h 11 0 16 0 (by decide))⟩,⟨(jointC h 11 0 16 1 (by decide)),⟨(jointC h 11 0 22 0 (by decide)),(jointC h 11 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 31 0 (by decide)),(jointC h 11 0 32 0 (by decide))⟩,⟨(jointC h 11 0 32 1 (by decide)),⟨(jointC h 11 0 35 0 (by decide)),(jointC h 11 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 113259898847256) (leaf 116558433779736)) (.fork (leaf 117657945423896) (.fork (leaf 136349643374616) (leaf 138548666662936)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12885426211) (leaf 12886237248))))) :=
  ⟨⟨⟨(jointC h 11 0 38 0 (by decide)),(jointC h 11 0 41 0 (by decide))⟩,⟨(jointC h 11 0 42 0 (by decide)),⟨(jointC h 11 0 59 0 (by decide)),(jointC h 11 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 22 0 (by decide)),⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩⟩,⟨(jointC h 16 1 25 0 (by decide)),⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362632278))))) :=
  ⟨⟨⟨(jointC h 16 1 32 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩,⟨(jointC h 16 1 35 0 (by decide)),⟨(jointC h 16 0 37 0 (by decide)),(jointC h 16 1 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩,⟨(jointC h 16 0 41 0 (by decide)),⟨(jointC h 16 1 41 0 (by decide)),(jointC h 16 1 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16644333688) (leaf 16912449571)) (.fork (leaf 16912769148) (.fork (leaf 98967723868206) (leaf 105564793733166)))) (.fork (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766))))) :=
  ⟨⟨⟨(jointC h 16 1 59 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩,⟨(jointC h 16 1 61 0 (by decide)),⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 32 0 (by decide)),⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩⟩,⟨(jointC h 22 0 37 0 (by decide)),⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117659421818926) (leaf 136351119769646)) (.fork (leaf 138550143057966) (.fork (leaf 105565196386356) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 116560312827956))))) :=
  ⟨⟨⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩,⟨(jointC h 22 0 61 0 (by decide)),⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 35 0 (by decide))⟩,⟨(jointC h 25 0 37 0 (by decide)),⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117659824472116) (leaf 136351522422836)) (.fork (leaf 138550545711156) (.fork (leaf 12885450816) (leaf 13087801408)))) (.fork (.fork (leaf 109964048269376) (.fork (leaf 112163071557696) (leaf 113262583201856))) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 136352327729216))))) :=
  ⟨⟨⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩,⟨(jointC h 25 0 61 0 (by decide)),⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 35 0 (by decide)),⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩⟩,⟨(jointC h 31 0 41 0 (by decide)),⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138551351017536) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362894422))))) :=
  ⟨⟨⟨(jointC h 31 0 61 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩,⟨(jointC h 32 1 35 0 (by decide)),⟨(jointC h 32 0 37 0 (by decide)),(jointC h 32 1 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩,⟨(jointC h 32 0 41 0 (by decide)),⟨(jointC h 32 1 41 0 (by decide)),(jointC h 32 1 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16644595832) (leaf 16912449603)) (.fork (leaf 16913031292) (.fork (leaf 112163608428616) (leaf 113263120072776)))) (.fork (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 136352864600136))) (.fork (leaf 138551887888456) (.fork (leaf 113263388508236) (leaf 116561923440716))))) :=
  ⟨⟨⟨(jointC h 32 1 59 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩,⟨(jointC h 32 1 61 0 (by decide)),⟨(jointC h 35 0 37 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 35 0 41 0 (by decide)),⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 59 0 (by decide))⟩⟩,⟨(jointC h 35 0 61 0 (by decide)),⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117661435084876) (leaf 136353133035596)) (.fork (leaf 138552156323916) (.fork (leaf 116562057658446) (leaf 117661569302606)))) (.fork (.fork (leaf 136353267253326) (leaf 138552290541646)) (.fork (leaf 117661971955796) (.fork (leaf 136353669906516) (leaf 138552693194836))))) :=
  ⟨⟨⟨(jointC h 37 0 42 0 (by decide)),(jointC h 37 0 59 0 (by decide))⟩,⟨(jointC h 37 0 61 0 (by decide)),⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 38 0 59 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩,⟨(jointC h 41 0 42 0 (by decide)),⟨(jointC h 41 0 59 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136353804124246) (leaf 138552827412566)) (.fork (leaf 138555109113976) (.fork (leaf 2236427) (leaf 2236555)))) (.fork (.fork (leaf 2301963) (.fork (leaf 2302091) (leaf 2482187))) (.fork (leaf 2531339) (.fork (leaf 2727947) (leaf 3022859))))) :=
  ⟨⟨⟨(jointC h 42 0 59 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩,⟨(jointC h 59 0 61 0 (by decide)),⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 11 0 (by decide)),⟨(endpointC h 4 1 11 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩⟩,⟨(endpointC h 4 0 25 0 (by decide)),⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3022987) (leaf 3088395)) (.fork (leaf 3088523) (.fork (leaf 3121291) (leaf 3137675)))) (.fork (.fork (leaf 3481611) (leaf 3481739)) (.fork (leaf 3514507) (.fork (leaf 3530891) (leaf 3580043))))) (.fork (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3743883) (.fork (leaf 3776523) (leaf 3776651)))) (.fork (.fork (leaf 3793035) (leaf 3940491)) (.fork (leaf 4137099) (.fork (leaf 2236563) (leaf 2302099)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 55 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩,⟨(endpointC h 4 1 59 0 (by decide)),⟨(endpointC h 4 1 61 0 (by decide)),(endpointC h 4 1 62 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 19 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩,⟨(endpointC h 4 1 21 1 (by decide)),⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩,⟨(endpointC h 4 1 35 1 (by decide)),⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 38 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩,⟨(endpointC h 4 1 59 1 (by decide)),⟨(endpointC h 8 1 7 0 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2482323) (leaf 2531475)) (.fork (leaf 2793619) (.fork (leaf 2924691) (leaf 3022995)))) (.fork (.fork (leaf 3088531) (leaf 3121299)) (.fork (leaf 3137683) (.fork (leaf 3481747) (leaf 3580051))))) :=
  ⟨⟨⟨(endpointC h 8 1 22 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩,⟨(endpointC h 8 1 41 0 (by decide)),⟨(endpointC h 8 1 49 0 (by decide)),(endpointC h 8 1 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩,⟨(endpointC h 8 1 62 0 (by decide)),⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3596435) (leaf 3678355)) (.fork (leaf 3743891) (.fork (leaf 3776659) (leaf 3842195)))) (.fork (.fork (leaf 3858579) (.fork (leaf 3940499) (leaf 4137107))) (.fork (leaf 4169875) (.fork (leaf 17516658712) (leaf 18321965080))))) :=
  ⟨⟨⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩,⟨(endpointC h 8 1 35 1 (by decide)),⟨(endpointC h 8 1 37 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 42 1 (by decide)),⟨(endpointC h 8 1 47 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩⟩,⟨(endpointC h 8 1 61 1 (by decide)),⟨(endpointC h 11 0 1 0 (by decide)),(endpointC h 11 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20335231000) (leaf 22482714648)) (.fork (leaf 24764416024) (.fork (leaf 25301286936) (leaf 25569722392)))) (.fork (.fork (leaf 25703940120) (leaf 28522512408)) (.fork (leaf 28790947864) (.fork (leaf 28925165592) (leaf 30133125144))))) :=
  ⟨⟨⟨(endpointC h 11 0 22 0 (by decide)),(endpointC h 11 0 38 0 (by decide))⟩,⟨(endpointC h 11 0 55 0 (by decide)),⟨(endpointC h 11 0 59 0 (by decide)),(endpointC h 11 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 62 0 (by decide)),(endpointC h 11 0 19 1 (by decide))⟩,⟨(endpointC h 11 0 21 1 (by decide)),⟨(endpointC h 11 0 22 1 (by decide)),(endpointC h 11 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30669996056) (leaf 30938431512)) (.fork (leaf 31072649240) (.fork (leaf 32280608792) (leaf 33891221528)))) (.fork (.fork (leaf 34159656984) (.fork (leaf 2236451) (leaf 2236579))) (.fork (leaf 2301987) (.fork (leaf 2465827) (leaf 2482211))))) :=
  ⟨⟨⟨(endpointC h 11 0 35 1 (by decide)),(endpointC h 11 0 37 1 (by decide))⟩,⟨(endpointC h 11 0 38 1 (by decide)),⟨(endpointC h 11 0 47 1 (by decide)),(endpointC h 11 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 61 1 (by decide)),⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩⟩,⟨(endpointC h 16 0 11 0 (by decide)),⟨(endpointC h 16 0 21 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2531363) (leaf 2727971)) (.fork (leaf 3022883) (.fork (leaf 3023011) (leaf 3088419)))) (.fork (.fork (leaf 3088547) (leaf 3137699)) (.fork (leaf 3481635) (.fork (leaf 3481763) (leaf 3530915))))) :=
  ⟨⟨⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩,⟨(endpointC h 16 0 55 0 (by decide)),⟨(endpointC h 16 1 55 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 59 0 (by decide)),(endpointC h 16 1 62 0 (by decide))⟩,⟨(endpointC h 16 0 19 1 (by decide)),⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3580067) (leaf 3678243)) (.fork (leaf 3678371) (.fork (leaf 3743779) (leaf 3776547)))) (.fork (.fork (leaf 3776675) (.fork (leaf 3940515) (leaf 4137123))) (.fork (leaf 18322145326) (.fork (leaf 18859016238) (leaf 20738064430))))) :=
  ⟨⟨⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩,⟨(endpointC h 16 1 31 1 (by decide)),⟨(endpointC h 16 0 35 1 (by decide)),(endpointC h 16 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 37 1 (by decide)),⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩⟩,⟨(endpointC h 22 0 7 0 (by decide)),⟨(endpointC h 22 0 11 0 (by decide)),(endpointC h 22 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22348677166) (leaf 22482894894)) (.fork (leaf 24764596270) (.fork (leaf 25569902638) (leaf 28522692654)))) (.fork (.fork (leaf 29327999022) (leaf 30133305390)) (.fork (leaf 30670176302) (.fork (leaf 30938611758) (leaf 32280789038))))) :=
  ⟨⟨⟨(endpointC h 22 0 37 0 (by decide)),(endpointC h 22 0 38 0 (by decide))⟩,⟨(endpointC h 22 0 55 0 (by decide)),⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 25 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩,⟨(endpointC h 22 0 35 1 (by decide)),⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33891401774) (leaf 34159837230)) (.fork (leaf 18322194484) (.fork (leaf 18859065396) (leaf 24764645428)))) (.fork (.fork (leaf 25301516340) (.fork (leaf 28522741812) (leaf 30133354548))) (.fork (leaf 30938660916) (.fork (leaf 32280838196) (leaf 33891450932))))) :=
  ⟨⟨⟨(endpointC h 22 0 59 1 (by decide)),(endpointC h 22 0 61 1 (by decide))⟩,⟨(endpointC h 25 0 7 0 (by decide)),⟨(endpointC h 25 0 11 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 59 0 (by decide)),⟨(endpointC h 25 0 19 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩,⟨(endpointC h 25 0 37 1 (by decide)),⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34159886388) (leaf 17516986432)) (.fork (leaf 18322292800) (.fork (leaf 18859163712) (leaf 20335558720)))) (.fork (.fork (leaf 20738211904) (leaf 22348824640)) (.fork (leaf 22483042368) (.fork (leaf 22885695552) (leaf 24764743744))))) :=
  ⟨⟨⟨(endpointC h 25 0 61 1 (by decide)),(endpointC h 31 0 1 0 (by decide))⟩,⟨(endpointC h 31 0 7 0 (by decide)),⟨(endpointC h 31 0 11 0 (by decide)),(endpointC h 31 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 25 0 (by decide)),(endpointC h 31 0 37 0 (by decide))⟩,⟨(endpointC h 31 0 38 0 (by decide)),⟨(endpointC h 31 0 41 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25301614656) (leaf 25570050112)) (.fork (leaf 25704267840) (.fork (leaf 26912227392) (leaf 28522840128)))) (.fork (.fork (leaf 28791275584) (.fork (leaf 28925493312) (leaf 29328146496))) (.fork (leaf 30133452864) (.fork (leaf 30670323776) (leaf 30938759232))))) :=
  ⟨⟨⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 31 0 61 0 (by decide))⟩,⟨(endpointC h 31 0 62 0 (by decide)),⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 21 1 (by decide)),⟨(endpointC h 31 0 22 1 (by decide)),(endpointC h 31 0 25 1 (by decide))⟩⟩,⟨(endpointC h 31 0 31 1 (by decide)),⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31072976960) (leaf 31475630144)) (.fork (leaf 31609847872) (.fork (leaf 32280936512) (leaf 33891549248)))) (.fork (.fork (leaf 34159984704) (leaf 2236483)) (.fork (leaf 2236611) (.fork (leaf 2302019) (leaf 2482243))))) :=
  ⟨⟨⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 41 1 (by decide))⟩,⟨(endpointC h 31 0 42 1 (by decide)),⟨(endpointC h 31 0 47 1 (by decide)),(endpointC h 31 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 61 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩,⟨(endpointC h 32 1 7 0 (by decide)),⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2531395) (leaf 2728003)) (.fork (leaf 3022915) (.fork (leaf 3088451) (leaf 3088579)))) (.fork (.fork (leaf 3137731) (.fork (leaf 3481795) (leaf 3530947))) (.fork (leaf 3580099) (.fork (leaf 3678403) (leaf 3743939))))) :=
  ⟨⟨⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩,⟨(endpointC h 32 0 55 0 (by decide)),⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 1 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 62 0 (by decide)),⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩⟩,⟨(endpointC h 32 1 25 1 (by decide)),⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3776579) (leaf 3776707)) (.fork (leaf 3940547) (.fork (leaf 4137155) (leaf 17517051976)))) (.fork (.fork (leaf 18322358344) (leaf 18859229256)) (.fork (leaf 20335624264) (.fork (leaf 20738277448) (leaf 22348890184))))) :=
  ⟨⟨⟨(endpointC h 32 0 37 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩,⟨(endpointC h 32 1 47 1 (by decide)),⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 35 0 1 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 11 0 (by decide))⟩,⟨(endpointC h 35 0 22 0 (by decide)),⟨(endpointC h 35 0 25 0 (by decide)),(endpointC h 35 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764809288) (leaf 25301680200)) (.fork (leaf 25570115656) (.fork (leaf 28522905672) (leaf 28925558856)))) (.fork (.fork (leaf 29328212040) (.fork (leaf 30133518408) (leaf 30938824776))) (.fork (leaf 32281002056) (.fork (leaf 34160050248) (leaf 18322391116))))) :=
  ⟨⟨⟨(endpointC h 35 0 55 0 (by decide)),(endpointC h 35 0 59 0 (by decide))⟩,⟨(endpointC h 35 0 61 0 (by decide)),⟨(endpointC h 35 0 19 1 (by decide)),(endpointC h 35 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 25 1 (by decide)),⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 37 1 (by decide))⟩⟩,⟨(endpointC h 35 0 47 1 (by decide)),⟨(endpointC h 35 0 61 1 (by decide)),(endpointC h 37 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18859262028) (leaf 19127697484)) (.fork (leaf 20335657036) (.fork (leaf 20738310220) (leaf 24764842060)))) (.fork (.fork (leaf 25301712972) (leaf 25570148428)) (.fork (leaf 25704366156) (.fork (leaf 28522938444) (leaf 29328244812))))) (.fork (.fork (.fork (leaf 29462462540) (leaf 30133551180)) (.fork (leaf 30670422092) (.fork (leaf 31609946188) (leaf 32281034828)))) (.fork (.fork (leaf 33891647564) (leaf 34160083020)) (.fork (leaf 18322407502) (.fork (leaf 18859278414) (leaf 20335673422)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 11 0 (by decide)),(endpointC h 37 0 13 0 (by decide))⟩,⟨(endpointC h 37 0 22 0 (by decide)),⟨(endpointC h 37 0 25 0 (by decide)),(endpointC h 37 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 59 0 (by decide)),(endpointC h 37 0 61 0 (by decide))⟩,⟨(endpointC h 37 0 62 0 (by decide)),⟨(endpointC h 37 0 19 1 (by decide)),(endpointC h 37 0 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 26 1 (by decide)),(endpointC h 37 0 31 1 (by decide))⟩,⟨(endpointC h 37 0 35 1 (by decide)),⟨(endpointC h 37 0 42 1 (by decide)),(endpointC h 37 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 59 1 (by decide)),(endpointC h 37 0 61 1 (by decide))⟩,⟨(endpointC h 38 0 7 0 (by decide)),⟨(endpointC h 38 0 11 0 (by decide)),(endpointC h 38 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20738326606) (leaf 22348939342)) (.fork (leaf 24764858446) (.fork (leaf 25301729358) (leaf 25570164814)))) (.fork (.fork (leaf 25704382542) (leaf 28522954830)) (.fork (leaf 29328261198) (.fork (leaf 30133567566) (leaf 30670438478))))) :=
  ⟨⟨⟨(endpointC h 38 0 25 0 (by decide)),(endpointC h 38 0 37 0 (by decide))⟩,⟨(endpointC h 38 0 55 0 (by decide)),⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 62 0 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩,⟨(endpointC h 38 0 25 1 (by decide)),⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30938873934) (leaf 32281051214)) (.fork (leaf 33891663950) (.fork (leaf 18322456660) (leaf 18859327572)))) (.fork (.fork (leaf 24764907604) (.fork (leaf 25301778516) (leaf 28523003988))) (.fork (leaf 30133616724) (.fork (leaf 30938923092) (leaf 31073140820))))) :=
  ⟨⟨⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩,⟨(endpointC h 38 0 59 1 (by decide)),⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 55 0 (by decide)),⟨(endpointC h 41 0 59 0 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩⟩,⟨(endpointC h 41 0 31 1 (by decide)),⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 41 0 38 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32281100372) (leaf 34160148564)) (.fork (leaf 18322473046) (.fork (leaf 18859343958) (leaf 20738392150)))) (.fork (.fork (leaf 24764923990) (leaf 25704448086)) (.fork (leaf 28523020374) (.fork (leaf 30133633110) (leaf 30938939478))))) :=
  ⟨⟨⟨(endpointC h 41 0 47 1 (by decide)),(endpointC h 41 0 61 1 (by decide))⟩,⟨(endpointC h 42 0 7 0 (by decide)),⟨(endpointC h 42 0 11 0 (by decide)),(endpointC h 42 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 55 0 (by decide)),(endpointC h 42 0 62 0 (by decide))⟩,⟨(endpointC h 42 0 19 1 (by decide)),⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322751608) (leaf 18859622520)) (.fork (leaf 24765202552) (.fork (leaf 25570508920) (leaf 28523298936)))) (.fork (.fork (leaf 30133911672) (.fork (leaf 30670782584) (leaf 30939218040))) (.fork (leaf 32281395320) (.fork (leaf 34160443512) (leaf 18322784380))))) :=
  ⟨⟨⟨(endpointC h 59 0 7 0 (by decide)),(endpointC h 59 0 11 0 (by decide))⟩,⟨(endpointC h 59 0 55 0 (by decide)),⟨(endpointC h 59 0 61 0 (by decide)),(endpointC h 59 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 31 1 (by decide)),⟨(endpointC h 59 0 35 1 (by decide)),(endpointC h 59 0 37 1 (by decide))⟩⟩,⟨(endpointC h 59 0 47 1 (by decide)),⟨(endpointC h 59 0 61 1 (by decide)),(endpointC h 61 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18859655292) (leaf 20336050300)) (.fork (leaf 20738703484) (.fork (leaf 22349316220) (leaf 22483533948)))) (.fork (.fork (leaf 22886187132) (leaf 24765235324)) (.fork (leaf 25302106236) (.fork (leaf 25704759420) (leaf 28523331708))))) :=
  ⟨⟨⟨(endpointC h 61 0 11 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩,⟨(endpointC h 61 0 25 0 (by decide)),⟨(endpointC h 61 0 37 0 (by decide)),(endpointC h 61 0 38 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 41 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩,⟨(endpointC h 61 0 59 0 (by decide)),⟨(endpointC h 61 0 62 0 (by decide)),(endpointC h 61 0 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28925984892) (leaf 30133944444)) (.fork (leaf 30670815356) (.fork (leaf 30939250812) (leaf 31073468540)))) (.fork (.fork (leaf 32281428092) (.fork (leaf 33892040828) (leaf 46574649350))) (.fork (leaf 7586487) (.fork (leaf 7881631) (leaf 46843117578))))) :=
  ⟨⟨⟨(endpointC h 61 0 22 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩,⟨(endpointC h 61 0 35 1 (by decide)),⟨(endpointC h 61 0 37 1 (by decide)),(endpointC h 61 0 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 47 1 (by decide)),⟨(endpointC h 61 0 59 1 (by decide)),(missingC h 2 (by decide))⟩⟩,⟨(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 2 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 3 1 (by decide) (by decide)),(missingC h 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67116753595) (leaf 8487913)) (.fork (leaf 8782861) (.fork (leaf 9077809) (leaf 9372757)))) (.fork (.fork (leaf 47514288148) (leaf 79332057797)) (.fork (leaf 9979039) (.fork (leaf 10273987) (leaf 10568935))))) :=
  ⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 4 2 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 5 2 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 2 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 2 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 8 2 (by decide) (by decide))⟩⟩⟩,⟨⟨(missingC h 9 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 9 3 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 3 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 3 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 3 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 10863883) (leaf 48185458718)) (.fork (leaf 91547361999) (.fork (leaf 11470165) (leaf 48453926946)))) (.fork (.fork (leaf 96514024147) (.fork (leaf 12076447) (leaf 12371395))) (.fork (leaf 12666343) (.fork (leaf 12961291) (leaf 13256239))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 3 (by decide) (by decide)),(missingC h 14 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 14 4 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 4 (by decide) (by decide)),(missingC h 16 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 5 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 17 5 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 5 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 5 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 20 5 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 5 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13551187) (leaf 49393565744)) (.fork (leaf 113561756385) (.fork (leaf 49527799858) (leaf 14157469)))) (.fork (.fork (leaf 116112204515) (leaf 14452417)) (.fork (leaf 14468803) (.fork (leaf 14747365) (leaf 14763751))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 5 (by decide) (by decide)),(missingC h 23 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 23 6 (by decide)),⟨(missingC h 24 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 6 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 24 7 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 6 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 7 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 6 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 7 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 15042313) (leaf 15058699)) (.fork (leaf 50064736314) (.fork (leaf 125777060587) (leaf 125911294699)))) (.fork (.fork (leaf 50198970428) (.fork (leaf 15664981) (leaf 128327508717))) (.fork (leaf 15959929) (.fork (leaf 16254877) (leaf 50601672770))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 6 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 7 (by decide) (by decide))⟩,⟨(missingC h 28 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 7 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 8 (by decide))⟩⟩⟩,⟨⟨(missingC h 29 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 29 8 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 8 (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 8 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 8 (by decide) (by decide)),(missingC h 32 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 135710384883) (leaf 16861159)) (.fork (leaf 50870140998) (.fork (leaf 140677047031) (leaf 17467441)))) (.fork (.fork (leaf 17762389) (leaf 18057337)) (.fork (leaf 18352285) (.fork (leaf 18647233) (leaf 18942181))))) :=
  ⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 9 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 9 (by decide) (by decide))⟩,⟨(missingC h 34 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 34 10 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 10 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 10 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 10 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 10 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 10 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 10 (by decide) (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19237129) (leaf 19532077)) (.fork (leaf 52078248024) (.fork (leaf 162557207305) (leaf 52212482138)))) (.fork (.fork (leaf 165107655435) (.fork (leaf 20449693) (leaf 20744641))) (.fork (leaf 21039589) (.fork (leaf 21334537) (leaf 52883652708))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 10 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 10 (by decide) (by decide))⟩,⟨(missingC h 43 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 43 11 (by decide)),(missingC h 44 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 12 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 12 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 12 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 12 (by decide) (by decide)),(missingC h 49 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 177322959637) (leaf 21940819)) (.fork (leaf 53152120936) (.fork (leaf 182289621785) (leaf 53286355050)))) (.fork (.fork (leaf 184840069915) (leaf 53420589164)) (.fork (leaf 187390518045) (.fork (leaf 53554823278) (leaf 189940966175))))) :=
  ⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 49 13 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 13 (by decide) (by decide))⟩,⟨(missingC h 51 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 51 14 (by decide)),(missingC h 52 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 15 (by decide)),(missingC h 53 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 53 16 (by decide)),⟨(missingC h 54 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 54 17 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23481103) (leaf 53823291506)) (.fork (leaf 194907628323) (.fork (leaf 24087385) (leaf 24382333)))) (.fork (.fork (leaf 24677281) (.fork (leaf 24972229) (leaf 25267177))) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157))))) :=
  ⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 17 (by decide) (by decide)),(missingC h 56 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 18 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 18 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 58 18 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 59 18 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 60 18 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 61 18 (by decide) (by decide))⟩⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 62 18 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 63 18 (by decide) (by decide)),(Wedge.Glued.capC h.sh (counters (t:=t) (p:=p) (d:=d)))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 37935634227203)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 4276485)))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 12645390409731) (leaf 21441483431939)))))) (.fork (.fork (.fork (.fork (leaf 13745036271623) (leaf 13745036271621)) (.fork (leaf 18143619719177) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (leaf 43433863553039) (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463))) (.fork (leaf 4260111) (.fork (leaf 44532435656719) (leaf 673482905652448238364382035976))))))) (.fork (.fork (.fork (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)))) (.fork (.fork (leaf 673463561658670717739598970888) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))))) (.fork (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 46732801122309) (leaf 31339638366229))) (.fork (leaf 48933971894293) (.fork (leaf 47830836387863) (leaf 30238247673863)))))) (.fork (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 688339999733990172990103502854) (.fork (leaf 4210967) (leaf 4325655)))) (.fork (.fork (leaf 48930482233365) (leaf 31337759285257)) (.fork (leaf 48929945329673) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))))) (.fork (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 66526426636313)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4276505) (leaf 4325657))) (.fork (leaf 4342041) (.fork (leaf 4374809) (leaf 85214097530891)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 51129237069845) (.fork (leaf 703197093815532109814848192524) (leaf 52229017165851))))) (.fork (.fork (.fork (leaf 17044242358287) (leaf 708149458509379421723259224078)) (.fork (leaf 4210975) (.fork (leaf 18144022437905) (leaf 18143888220177)))) (.fork (.fork (leaf 53328528744465) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078338053)))))) (.fork (.fork (.fork (.fork (leaf 727958917284696616160911966214) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4309287) (leaf 4358439)))) (.fork (.fork (leaf 4374823) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 95111044505643) (leaf 95110776053797))))) (.fork (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (.fork (leaf 95111044505613) (leaf 95115071070253)))) (.fork (.fork (leaf 95111849812005) (.fork (leaf 95110776004621) (leaf 95115071037477))) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453))))))) (.fork (.fork (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4358445)) (.fork (leaf 61026049810447) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 69826437963823))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4292911)) (.fork (leaf 4358447) (.fork (leaf 4374831) (leaf 26941189365777)))) (.fork (.fork (leaf 62125695688749) (.fork (leaf 62125695672337) (leaf 63225610018867))) (.fork (leaf 757673105447744466510940487698) (.fork (leaf 31339772813363) (leaf 4210995)))))) (.fork (.fork (.fork (.fork (leaf 4374835) (leaf 33538930286643)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)))) (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625468075538427215415115796)) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 66528305684533) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4358453)) (.fork (leaf 65424633258007) (.fork (leaf 31339772813337) (leaf 66524279136309)))) (.fork (.fork (leaf 66524279136281) (.fork (leaf 66524279119897) (leaf 67623924949019))) (.fork (leaf 33539064504365) (.fork (leaf 33538661785629) (leaf 68723570810925))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570745373) (leaf 69823216705583)) (.fork (leaf 69823216672815) (.fork (leaf 69823216607263) (leaf 4399639)))) (.fork (.fork (leaf 54430456635395) (leaf 54430859288579)) (.fork (leaf 46734412128261) (.fork (leaf 802244386511814691661852196868) (leaf 802244386511778662864833232900))))) (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 51132995575877)) (.fork (leaf 4227397) (.fork (leaf 4342085) (leaf 4391237)))) (.fork (.fork (leaf 817101480593356630685620125706) (leaf 817101480593356629586108497930)) (.fork (leaf 44535523156043) (.fork (leaf 4211019) (leaf 4292939)))))) (.fork (.fork (.fork (.fork (leaf 4342091) (leaf 4391243)) (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)))) (.fork (.fork (leaf 822053845287149898848545570828) (leaf 4227405)) (.fork (leaf 4342093) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358))))) (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 62129856716879) (leaf 69826438225999)))) (.fork (.fork (leaf 4211023) (.fork (leaf 62127843434573) (leaf 44535523155985))) (.fork (leaf 62127843434513) (.fork (leaf 62127843418129) (leaf 62128917192721))))))) (.fork (.fork (.fork (.fork (.fork (leaf 63227757764691) (leaf 51133398294611)) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062539150880236142612) (leaf 66528305946709)))) (.fork (.fork (leaf 4342101) (leaf 47834326425623)) (.fork (leaf 66528440164439) (.fork (leaf 66526426882133) (leaf 48934106603545))))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865689)) (.fork (leaf 66526963769369) (.fork (leaf 51133398278171) (leaf 51133398212635)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626072629275) (leaf 68725718605909))) (.fork (leaf 68725718605901) (.fork (leaf 68725718556749) (leaf 68725718556701)))))) (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 861672762837928402911926779932)) (.fork (leaf 861672762837928402911926845468) (.fork (leaf 861672761804897222335639683100) (leaf 861672762837928402911926845516)))) (.fork (.fork (leaf 4342109) (leaf 69825364451415)) (.fork (leaf 69825364418591) (.fork (leaf 4366867) (leaf 124801751228515))))) (.fork (.fork (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 57731139264581))) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 61029942616163) (leaf 57731273482279)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 66528037642343)) (.fork (leaf 66528037642341) (.fork (leaf 891386950410702958152473182248) (leaf 70926621089897)))) (.fork (.fork (leaf 4358505) (leaf 61030076801099)) (.fork (leaf 67627146567755) (.fork (leaf 62129722712109) (leaf 62129722662957))))) (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792233005) (.fork (leaf 69826572574827) (leaf 62129856929871)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 69826572574799) (leaf 69826572574767))) (.fork (leaf 62129856700463) (.fork (leaf 69826438324271) (leaf 69826438094895)))))) (.fork (.fork (.fork (.fork (leaf 70927023743087) (leaf 70926084202601)) (.fork (leaf 70926084186193) (.fork (leaf 70926084153425) (leaf 911196409186092209084383756336)))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208))))) (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095)))) (.fork (.fork (leaf 4358513) (.fork (leaf 4391281) (leaf 66528306159669))) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329169461)) (.fork (leaf 69827109511283) (.fork (leaf 66528440377431) (leaf 66528440377399)))) (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279095) (leaf 66528440148023))))) (.fork (.fork (.fork (leaf 70927023808631) (leaf 66528440393833)) (.fork (leaf 66528440295481) (.fork (leaf 66528306077785) (leaf 66528306077753)))) (.fork (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776))) (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)))))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4276601)) (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4391289) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451))))) (.fork (.fork (.fork (leaf 137997233135739) (leaf 137997098901619)) (.fork (leaf 137997098901611) (.fork (leaf 137997233119347) (leaf 137997233119339)))) (.fork (.fork (leaf 137997233119323) (.fork (leaf 137997233119291) (leaf 70927023841403))) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4243837) (leaf 4268551)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243728959) (leaf 945862961526514563876414799934)) (.fork (leaf 4235779) (.fork (leaf 4292991) (leaf 4325759)))) (.fork (.fork (leaf 4358527) (leaf 70927023841401)) (.fork (leaf 70927023841393) (.fork (leaf 70927023808625) (leaf 70927023743073))))) (.fork (.fork (.fork (leaf 70926889590897) (leaf 107211310260227)) (.fork (leaf 80823165411331) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))))) (.fork (.fork (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 108311090339971)))) (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4473221)) (.fork (leaf 4571525) (.fork (leaf 78624276406403) (leaf 91818415939715))))) (.fork (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 109412615250051)))) (.fork (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 110512261111943))) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 110512261111941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888)) (.fork (leaf 128106594902153) (.fork (leaf 4456841) (leaf 4473225)))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 112711552868493))))) (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 113809185431687) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)))) (.fork (.fork (leaf 985462536780692576485103419406) (.fork (leaf 985452865374135659451705769998) (leaf 131405532487823))) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4505999)))))) (.fork (.fork (.fork (.fork (leaf 4571535) (leaf 88520417992841)) (.fork (leaf 114909770817673) (.fork (leaf 88520417943569) (leaf 97317584773137)))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)) (.fork (leaf 4424081) (.fork (leaf 4506001) (leaf 4571537))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 117108525670533)))) (.fork (.fork (leaf 1000319630567095617528907464724) (.fork (leaf 1000309959160538700495509815316) (leaf 134704470073493))) (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 4522389)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 87421577486363) (leaf 120407194820635)) (.fork (leaf 102814740275227) (.fork (leaf 120406926319643) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4571547))))) (.fork (.fork (.fork (leaf 88521223397525) (leaf 88521223397517)) (.fork (leaf 121506572230805) (.fork (leaf 105014166282395) (leaf 122606352326811)))) (.fork (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 123705863954577))) (.fork (leaf 123708011454623) (.fork (leaf 123705863938193) (leaf 123708011454621)))))) (.fork (.fork (.fork (.fork (leaf 123708011454609) (leaf 123708011454497)) (.fork (leaf 1030024147065341137164166103072) (.fork (leaf 141302345244833) (leaf 4424097)))) (.fork (.fork (leaf 4489633) (leaf 4571553)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 125906229502117) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 101717107876007))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128104447402149) (leaf 128105521225897)) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 4424105) (leaf 4456873))))) (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 129204361732267)))) (.fork (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181))) (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373)))))) (.fork (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301)))) (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))))) (.fork (.fork (.fork (leaf 4489645) (leaf 105015105904807)) (.fork (leaf 131404458746023) (.fork (leaf 105015105871919) (leaf 105015105675311)))) (.fork (.fork (leaf 131404458745903) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))) (.fork (leaf 1064700371882249584611865772078) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4407727)) (.fork (leaf 4489647) (.fork (leaf 97318524526761) (leaf 106114751783085)))) (.fork (.fork (leaf 97318524526737) (leaf 106114751766697)) (.fork (leaf 97318390276241) (.fork (leaf 106114751766673) (leaf 102816619602099))))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 101717107974323)) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465668652625655670014004)))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 4424117)) (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 135802102669463)))))) (.fork (.fork (.fork (.fork (leaf 105015642841255) (leaf 135802505322663)) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 1084509830141125496230477217846) (leaf 1084509830362490931464203583542)))) (.fork (.fork (leaf 106115691389111) (leaf 136905775063223)) (.fork (leaf 4407735) (.fork (leaf 106115288719541) (leaf 101717107974313))))) (.fork (.fork (.fork (leaf 106115288719529) (leaf 136902151184567)) (.fork (leaf 136901614297257) (.fork (leaf 106115288703145) (leaf 136902151184565)))) (.fork (.fork (leaf 136901614280873) (.fork (leaf 136902151184553) (leaf 138001528610971))) (.fork (leaf 106115557187757) (.fork (leaf 106115557138605) (leaf 106115557073053))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139101174472877) (leaf 139100905971885)) (.fork (leaf 106115691405495) (.fork (leaf 106115691405487) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (leaf 106115691307167)) (.fork (leaf 106115691421857) (.fork (leaf 106115691389089) (leaf 106115557171361))))) (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)))) (.fork (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))))) (.fork (.fork (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 117111478853765))))) (.fork (.fork (.fork (leaf 125908377247941) (leaf 1119166712108040132263515553860)) (.fork (leaf 1119166712108022117865006071876) (.fork (leaf 114912724066501) (leaf 119311307448517)))) (.fork (.fork (leaf 4473285) (.fork (leaf 4587973) (leaf 118211393167559))) (.fork (leaf 113812943986823) (.fork (leaf 1124119076801887445271303995462) (leaf 122609976598727)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4587975) (leaf 119310502125765)) (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 119310502125705)))) (.fork (.fork (leaf 114912455598217) (leaf 128107668906181)) (.fork (leaf 119310502109321) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))))) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364040) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (.fork (leaf 4587977) (leaf 120410416455883))) (.fork (leaf 129206509478091) (.fork (leaf 1134023806189564056888371396682) (leaf 1134023806189555049689116655690)))))) (.fork (.fork (.fork (.fork (leaf 114912858317003) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4587979)))) (.fork (.fork (leaf 121509793849541) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))))) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061)))) (.fork (.fork (leaf 4538829) (.fork (leaf 4587981) (leaf 122609439695047))) (.fork (leaf 113813078204559) (.fork (leaf 131406606491851) (leaf 122609439694991))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122609439662223) (leaf 1143928535577245169356555534414)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143923699357457876775989264462)))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679))))) (.fork (.fork (.fork (leaf 4587983) (leaf 114912858317001)) (.fork (leaf 123709085573325) (.fork (leaf 114912858316945) (leaf 123709085573321)))) (.fork (.fork (leaf 114912858284177) (.fork (leaf 123709085556937) (leaf 114912724066449))) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 1153833264669805403740172337234)))))) (.fork (.fork (.fork (.fork (leaf 4522451) (leaf 121510330785989)) (.fork (leaf 134705007206597) (.fork (leaf 121510330671253) (leaf 1158785629363652716748094996564)))) (.fork (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 1158785629363652716749034913876) (leaf 1163737993836125587323841855574))))) (.fork (.fork (.fork (leaf 1163737994057491022557568221270) (leaf 1163730740281207899548793618518)) (.fork (leaf 1163737994057491022557568614486) (.fork (leaf 123710025179351) (leaf 123709622509781)))) (.fork (.fork (leaf 119311441764553) (.fork (leaf 123709622509769) (leaf 136904298930391))) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 136903762026697))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904298930377) (leaf 136904298930265)) (.fork (leaf 122610379350171) (.fork (leaf 138003542139035) (leaf 122610245001371)))) (.fork (.fork (leaf 138003676356763) (leaf 138003407790235)) (.fork (leaf 123709890978005) (.fork (leaf 123709890977997) (leaf 139103322218715))))) (.fork (.fork (.fork (leaf 139103053766861) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (leaf 139103053717709)) (.fork (leaf 123710025195735) (.fork (leaf 123710025195727) (leaf 123710025162959)))))) (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 123710025097375)) (.fork (leaf 123710025212065) (.fork (leaf 141302345490649) (leaf 123710025179297)))) (.fork (.fork (leaf 141302345490593) (leaf 141302345474265)) (.fork (leaf 123709890961569) (.fork (leaf 141302345474209) (leaf 141302345441441))))) (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)))) (.fork (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4456929))) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 129208120270947) (.fork (leaf 127008828317795) (leaf 127008828055651)))) (.fork (.fork (leaf 129207851311203) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4473315) (leaf 4506083))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705812644067) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 4588005) (leaf 131407143526599))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 136904835915977)))))) (.fork (.fork (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))) (.fork (.fork (leaf 136904835670185) (leaf 138004750229731)) (.fork (leaf 131407411962059) (.fork (leaf 138004481728715) (leaf 129207851638955))))) (.fork (.fork (.fork (leaf 130307900154029) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 131407411798191) (leaf 131407143362735)))) (.fork (.fork (leaf 1223161534459014884902751813742) (.fork (leaf 4489711) (leaf 4588015))) (.fork (leaf 4530727) (.fork (leaf 135806129692899) (leaf 138005152948451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 139104933028083) (.fork (leaf 136905641320629) (leaf 139104664576213)))) (.fork (.fork (leaf 139104664576181) (leaf 134706483601589)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 139104664461525)) (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 134705544077493)))) (.fork (.fork (leaf 1238016210652010589123188785268) (.fork (leaf 1238015001726190974494014079092) (leaf 141304224751861))) (.fork (leaf 4424181) (.fork (leaf 4473333) (leaf 4522485)))))) (.fork (.fork (.fork (.fork (leaf 4588021) (leaf 136905775538359)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 136905641238745)))) (.fork (.fork (leaf 141303956185273) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221737177612408))))) (.fork (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4497955)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4588025) (leaf 139105067229403))) (.fork (leaf 139105067229371) (.fork (leaf 139105067229307) (leaf 139105067163867))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067163835) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 141304224768245)))) (.fork (.fork (leaf 141304224768221) (leaf 139105067245789)) (.fork (leaf 1257824460501553204927940493436) (.fork (leaf 4440573) (leaf 4465183))))) (.fork (.fork (.fork (leaf 4522493) (leaf 4555261)) (.fork (leaf 4588029) (.fork (leaf 4432411) (leaf 141304224751841)))) (.fork (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745))) (.fork (leaf 141303419248833) (.fork (leaf 1267728283084220674327277207680) (leaf 4424193)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945))))) (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735)))) (.fork (.fork (leaf 1597507) (.fork (leaf 1613893) (leaf 1630279))) (.fork (leaf 1663051) (.fork (leaf 1679437) (leaf 1695823))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1794139) (leaf 1810525)))) (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (.fork (leaf 1892455) (leaf 1908841))))) (.fork (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (.fork (leaf 2007157) (leaf 2023543)))) (.fork (.fork (leaf 2039929) (leaf 2072701)) (.fork (leaf 2105473) (.fork (leaf 137998441078801) (leaf 99517546799151)))))) (.fork (.fork (.fork (.fork (leaf 138000454344751) (leaf 99517815234611)) (.fork (leaf 117110135758901) (.fork (leaf 138000991215671) (leaf 1204235)))) (.fork (.fork (leaf 1204363) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 1335435) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12885426187) (leaf 12886040640)))) (.fork (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13825564750) (leaf 14227767307)) (.fork (leaf 14228217940) (.fork (leaf 14362435670) (leaf 16644137080)))) (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 10201751576) (.fork (leaf 1204259) (leaf 1335443))))) (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12886106176) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422977096) (.fork (leaf 13691412556) (leaf 13825630286))) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16644202616)))))) (.fork (.fork (.fork (.fork (leaf 16912638076) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (leaf 105563317338136) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))))) (.fork (.fork (.fork (leaf 113259898847256) (leaf 116558433779736)) (.fork (leaf 117657945423896) (.fork (leaf 136349643374616) (leaf 138548666662936)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12885426211) (leaf 12886237248)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362632278))))) (.fork (.fork (.fork (leaf 16644333688) (leaf 16912449571)) (.fork (leaf 16912769148) (.fork (leaf 98967723868206) (leaf 105564793733166)))) (.fork (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766)))))) (.fork (.fork (.fork (.fork (leaf 117659421818926) (leaf 136351119769646)) (.fork (leaf 138550143057966) (.fork (leaf 105565196386356) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 116560312827956))))) (.fork (.fork (.fork (leaf 117659824472116) (leaf 136351522422836)) (.fork (leaf 138550545711156) (.fork (leaf 12885450816) (leaf 13087801408)))) (.fork (.fork (leaf 109964048269376) (.fork (leaf 112163071557696) (leaf 113262583201856))) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 136352327729216))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138551351017536) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362894422))))) (.fork (.fork (.fork (leaf 16644595832) (leaf 16912449603)) (.fork (leaf 16913031292) (.fork (leaf 112163608428616) (leaf 113263120072776)))) (.fork (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 136352864600136))) (.fork (leaf 138551887888456) (.fork (leaf 113263388508236) (leaf 116561923440716)))))) (.fork (.fork (.fork (.fork (leaf 117661435084876) (leaf 136353133035596)) (.fork (leaf 138552156323916) (.fork (leaf 116562057658446) (leaf 117661569302606)))) (.fork (.fork (leaf 136353267253326) (leaf 138552290541646)) (.fork (leaf 117661971955796) (.fork (leaf 136353669906516) (leaf 138552693194836))))) (.fork (.fork (.fork (leaf 136353804124246) (leaf 138552827412566)) (.fork (leaf 138555109113976) (.fork (leaf 2236427) (leaf 2236555)))) (.fork (.fork (leaf 2301963) (.fork (leaf 2302091) (leaf 2482187))) (.fork (leaf 2531339) (.fork (leaf 2727947) (leaf 3022859)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3022987) (leaf 3088395)) (.fork (leaf 3088523) (.fork (leaf 3121291) (leaf 3137675)))) (.fork (.fork (leaf 3481611) (leaf 3481739)) (.fork (leaf 3514507) (.fork (leaf 3530891) (leaf 3580043))))) (.fork (.fork (.fork (leaf 3678219) (leaf 3678347)) (.fork (leaf 3743883) (.fork (leaf 3776523) (leaf 3776651)))) (.fork (.fork (leaf 3793035) (leaf 3940491)) (.fork (leaf 4137099) (.fork (leaf 2236563) (leaf 2302099)))))) (.fork (.fork (.fork (.fork (leaf 2482323) (leaf 2531475)) (.fork (leaf 2793619) (.fork (leaf 2924691) (leaf 3022995)))) (.fork (.fork (leaf 3088531) (leaf 3121299)) (.fork (leaf 3137683) (.fork (leaf 3481747) (leaf 3580051))))) (.fork (.fork (.fork (leaf 3596435) (leaf 3678355)) (.fork (leaf 3743891) (.fork (leaf 3776659) (leaf 3842195)))) (.fork (.fork (leaf 3858579) (.fork (leaf 3940499) (leaf 4137107))) (.fork (leaf 4169875) (.fork (leaf 17516658712) (leaf 18321965080))))))) (.fork (.fork (.fork (.fork (.fork (leaf 20335231000) (leaf 22482714648)) (.fork (leaf 24764416024) (.fork (leaf 25301286936) (leaf 25569722392)))) (.fork (.fork (leaf 25703940120) (leaf 28522512408)) (.fork (leaf 28790947864) (.fork (leaf 28925165592) (leaf 30133125144))))) (.fork (.fork (.fork (leaf 30669996056) (leaf 30938431512)) (.fork (leaf 31072649240) (.fork (leaf 32280608792) (leaf 33891221528)))) (.fork (.fork (leaf 34159656984) (.fork (leaf 2236451) (leaf 2236579))) (.fork (leaf 2301987) (.fork (leaf 2465827) (leaf 2482211)))))) (.fork (.fork (.fork (.fork (leaf 2531363) (leaf 2727971)) (.fork (leaf 3022883) (.fork (leaf 3023011) (leaf 3088419)))) (.fork (.fork (leaf 3088547) (leaf 3137699)) (.fork (leaf 3481635) (.fork (leaf 3481763) (leaf 3530915))))) (.fork (.fork (.fork (leaf 3580067) (leaf 3678243)) (.fork (leaf 3678371) (.fork (leaf 3743779) (leaf 3776547)))) (.fork (.fork (leaf 3776675) (.fork (leaf 3940515) (leaf 4137123))) (.fork (leaf 18322145326) (.fork (leaf 18859016238) (leaf 20738064430)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 22348677166) (leaf 22482894894)) (.fork (leaf 24764596270) (.fork (leaf 25569902638) (leaf 28522692654)))) (.fork (.fork (leaf 29327999022) (leaf 30133305390)) (.fork (leaf 30670176302) (.fork (leaf 30938611758) (leaf 32280789038))))) (.fork (.fork (.fork (leaf 33891401774) (leaf 34159837230)) (.fork (leaf 18322194484) (.fork (leaf 18859065396) (leaf 24764645428)))) (.fork (.fork (leaf 25301516340) (.fork (leaf 28522741812) (leaf 30133354548))) (.fork (leaf 30938660916) (.fork (leaf 32280838196) (leaf 33891450932)))))) (.fork (.fork (.fork (.fork (leaf 34159886388) (leaf 17516986432)) (.fork (leaf 18322292800) (.fork (leaf 18859163712) (leaf 20335558720)))) (.fork (.fork (leaf 20738211904) (leaf 22348824640)) (.fork (leaf 22483042368) (.fork (leaf 22885695552) (leaf 24764743744))))) (.fork (.fork (.fork (leaf 25301614656) (leaf 25570050112)) (.fork (leaf 25704267840) (.fork (leaf 26912227392) (leaf 28522840128)))) (.fork (.fork (leaf 28791275584) (.fork (leaf 28925493312) (leaf 29328146496))) (.fork (leaf 30133452864) (.fork (leaf 30670323776) (leaf 30938759232))))))) (.fork (.fork (.fork (.fork (.fork (leaf 31072976960) (leaf 31475630144)) (.fork (leaf 31609847872) (.fork (leaf 32280936512) (leaf 33891549248)))) (.fork (.fork (leaf 34159984704) (leaf 2236483)) (.fork (leaf 2236611) (.fork (leaf 2302019) (leaf 2482243))))) (.fork (.fork (.fork (leaf 2531395) (leaf 2728003)) (.fork (leaf 3022915) (.fork (leaf 3088451) (leaf 3088579)))) (.fork (.fork (leaf 3137731) (.fork (leaf 3481795) (leaf 3530947))) (.fork (leaf 3580099) (.fork (leaf 3678403) (leaf 3743939)))))) (.fork (.fork (.fork (.fork (leaf 3776579) (leaf 3776707)) (.fork (leaf 3940547) (.fork (leaf 4137155) (leaf 17517051976)))) (.fork (.fork (leaf 18322358344) (leaf 18859229256)) (.fork (leaf 20335624264) (.fork (leaf 20738277448) (leaf 22348890184))))) (.fork (.fork (.fork (leaf 24764809288) (leaf 25301680200)) (.fork (leaf 25570115656) (.fork (leaf 28522905672) (leaf 28925558856)))) (.fork (.fork (leaf 29328212040) (.fork (leaf 30133518408) (leaf 30938824776))) (.fork (leaf 32281002056) (.fork (leaf 34160050248) (leaf 18322391116))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 18859262028) (leaf 19127697484)) (.fork (leaf 20335657036) (.fork (leaf 20738310220) (leaf 24764842060)))) (.fork (.fork (leaf 25301712972) (leaf 25570148428)) (.fork (leaf 25704366156) (.fork (leaf 28522938444) (leaf 29328244812))))) (.fork (.fork (.fork (leaf 29462462540) (leaf 30133551180)) (.fork (leaf 30670422092) (.fork (leaf 31609946188) (leaf 32281034828)))) (.fork (.fork (leaf 33891647564) (leaf 34160083020)) (.fork (leaf 18322407502) (.fork (leaf 18859278414) (leaf 20335673422)))))) (.fork (.fork (.fork (.fork (leaf 20738326606) (leaf 22348939342)) (.fork (leaf 24764858446) (.fork (leaf 25301729358) (leaf 25570164814)))) (.fork (.fork (leaf 25704382542) (leaf 28522954830)) (.fork (leaf 29328261198) (.fork (leaf 30133567566) (leaf 30670438478))))) (.fork (.fork (.fork (leaf 30938873934) (leaf 32281051214)) (.fork (leaf 33891663950) (.fork (leaf 18322456660) (leaf 18859327572)))) (.fork (.fork (leaf 24764907604) (.fork (leaf 25301778516) (leaf 28523003988))) (.fork (leaf 30133616724) (.fork (leaf 30938923092) (leaf 31073140820))))))) (.fork (.fork (.fork (.fork (.fork (leaf 32281100372) (leaf 34160148564)) (.fork (leaf 18322473046) (.fork (leaf 18859343958) (leaf 20738392150)))) (.fork (.fork (leaf 24764923990) (leaf 25704448086)) (.fork (leaf 28523020374) (.fork (leaf 30133633110) (leaf 30938939478))))) (.fork (.fork (.fork (leaf 18322751608) (leaf 18859622520)) (.fork (leaf 24765202552) (.fork (leaf 25570508920) (leaf 28523298936)))) (.fork (.fork (leaf 30133911672) (.fork (leaf 30670782584) (leaf 30939218040))) (.fork (leaf 32281395320) (.fork (leaf 34160443512) (leaf 18322784380)))))) (.fork (.fork (.fork (.fork (leaf 18859655292) (leaf 20336050300)) (.fork (leaf 20738703484) (.fork (leaf 22349316220) (leaf 22483533948)))) (.fork (.fork (leaf 22886187132) (leaf 24765235324)) (.fork (leaf 25302106236) (.fork (leaf 25704759420) (leaf 28523331708))))) (.fork (.fork (.fork (leaf 28925984892) (leaf 30133944444)) (.fork (leaf 30670815356) (.fork (leaf 30939250812) (leaf 31073468540)))) (.fork (.fork (leaf 32281428092) (.fork (leaf 33892040828) (leaf 46574649350))) (.fork (leaf 7586487) (.fork (leaf 7881631) (leaf 46843117578)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67116753595) (leaf 8487913)) (.fork (leaf 8782861) (.fork (leaf 9077809) (leaf 9372757)))) (.fork (.fork (leaf 47514288148) (leaf 79332057797)) (.fork (leaf 9979039) (.fork (leaf 10273987) (leaf 10568935))))) (.fork (.fork (.fork (leaf 10863883) (leaf 48185458718)) (.fork (leaf 91547361999) (.fork (leaf 11470165) (leaf 48453926946)))) (.fork (.fork (leaf 96514024147) (.fork (leaf 12076447) (leaf 12371395))) (.fork (leaf 12666343) (.fork (leaf 12961291) (leaf 13256239)))))) (.fork (.fork (.fork (.fork (leaf 13551187) (leaf 49393565744)) (.fork (leaf 113561756385) (.fork (leaf 49527799858) (leaf 14157469)))) (.fork (.fork (leaf 116112204515) (leaf 14452417)) (.fork (leaf 14468803) (.fork (leaf 14747365) (leaf 14763751))))) (.fork (.fork (.fork (leaf 15042313) (leaf 15058699)) (.fork (leaf 50064736314) (.fork (leaf 125777060587) (leaf 125911294699)))) (.fork (.fork (leaf 50198970428) (.fork (leaf 15664981) (leaf 128327508717))) (.fork (leaf 15959929) (.fork (leaf 16254877) (leaf 50601672770))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135710384883) (leaf 16861159)) (.fork (leaf 50870140998) (.fork (leaf 140677047031) (leaf 17467441)))) (.fork (.fork (leaf 17762389) (leaf 18057337)) (.fork (leaf 18352285) (.fork (leaf 18647233) (leaf 18942181))))) (.fork (.fork (.fork (leaf 19237129) (leaf 19532077)) (.fork (leaf 52078248024) (.fork (leaf 162557207305) (leaf 52212482138)))) (.fork (.fork (leaf 165107655435) (.fork (leaf 20449693) (leaf 20744641))) (.fork (leaf 21039589) (.fork (leaf 21334537) (leaf 52883652708)))))) (.fork (.fork (.fork (.fork (leaf 177322959637) (leaf 21940819)) (.fork (leaf 53152120936) (.fork (leaf 182289621785) (leaf 53286355050)))) (.fork (.fork (leaf 184840069915) (leaf 53420589164)) (.fork (leaf 187390518045) (.fork (leaf 53554823278) (leaf 189940966175))))) (.fork (.fork (.fork (leaf 23481103) (leaf 53823291506)) (.fork (leaf 194907628323) (.fork (leaf 24087385) (leaf 24382333)))) (.fork (.fork (leaf 24677281) (.fork (leaf 24972229) (leaf 25267177))) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [281815159094112616011870430550123876360,43893531317140859200334999466348554,37192311238413279203340,29856974738307892275596510602104846,244597423605448176702958263867608043541,244597423605448176703030374238472605738,297767599082865471574570125482344321071,249914984625695158228834904699001540657,34387775710035903254579,337644439144631823594504201035474407477,297767842154853557047076814216054706268,200727545178449032575217684647669960799,1911588589766211018007340781702,3644649027684030516660369002631,186104251986542214890497141950568992914,305741587804228498985678562294759821649,186104251986539797038821883895200616804,204715715923834479875035254791665914247,8478221253777267287620030951121044122017063599828316554872062095535121499003466592921044899697049,180786690887054981592196098807461843354,13063327776339870628582191630913950,33208048925585166307745,11419348243919151584335620610278467344145584550,22717804197570936019325552790081994,2345800065678091407952945602100753463159248472015815785975652565488092,2228539930171862519384753443318,15543233681999772381165414398216786100547540792377166790653272013452651410055972786687]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 35099795815012122949630972685527321976070273748280885916987905599433169219573305709803465298571236118660967081357372492934738685352794086690234428817057843213055082676723331531139395217822555475056660129139456326859639542000818467692742189400265036239854851480933688152203739106323287704476020042556575061850871503154508632091856848591042603140168075582252448923631502368958040353208239087990794958372315322944053101592955043537617284976278941947703486550693714832895041136698883579583949699817101012094604329069512201006197478183717942016620403051069369312983418560329566627658466674571680510910979476577669284477244448550594307226667134855855881690253738081350174462763301755771191514865604712053942456603537989966587903274689083049744959798220514585350902411893078170355380683473787084493472516934191025653285485882151726294660794191808339499817661372274251118130246207679060620535044540892812176802161853214488355997303999823778885824678590478670782536667267129419131466876053250439003483332023058598750881915599692828846758002073861253347904900819558475544873427224457320119926183717880149422416585724193109081683959667079415302066985356105925659688949331136581397482315219348492404447753500243233511498644777193305436390421430706081519299111662313449187250120989917636968064487571534563049231839697327444231457289932613763785426778119187498140140925756222493153460326320070826393357410880215198858702191241885741589885872716842824495574480473028556647349344619642901314478298250684279925605884060593814806859320770797968973615432159612440623367922140012568548790801491343617295208527584541924156779135192926376137830521414426760297542984706366532326243058913034437525951288549454388898581025170865824432255899174471136254784997723228619217123455184950113436501678126193866633763417513714695894318870895341700271343600868750822479903594513915938431564383213573860753117862129117447782476764505023860869749202247739544169739306941630048720086512388471497086923683990705553938417672598675934572260955023548253042583699644569630782145648249271894748595991066554180069985573873878897814834210451856525612866838900475257858065790371161790148072315864105442796678212230844967449780843827470110999298073583655438869189632454875349234982158092563862562714461511537944361977777256507503134950896091447273374642560714762073902087503899989931775167716045518839923535172607969122111293893797410784348452779360823966702488334425975557090513819224744059679775292480854506367998664594194258250683156184191349777376943485816679098740055366158839645796335431447347120315829521934590422455643255009156328540869478101202297634051638210570940360036003336304909241178893261529463936060980598192623072337398206438222240255421854367014299543717074887203517468696164565598697517704377271932183025919162561078331666851850984638184201686463383414863091243051064806477822)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2795589178279578608743152335584827031729545696354209436247,38944762041267400733681391961641621,252573765135816230549585931142220649133,2069084283749178021665724448001423702397615,42512821916204311943080085215843018,180786690887057399296261342489443832560,2341300876828104719811335405163223560131313,180786690887057399296261375476134843123,4536095224758256227553485591284,32886730854116157514563312765433374896712696566520,29856974738307891843248747082846972,249914984625687904231195323970551976701,334986226631124635566015799560618382078,38944762046103104174287087970194366,22717804196366732980586534314742722,8478221253777267287620030951121044122017063581867922755252180059585505128501811364093176712369115,22068687851214777970012097658524639,2308629783299049774904388932634775343338466,40891873363221060489675871935042532,204715716399240931661029344854877541350,13738239170499473369203402596375472641592136679,43567269502090665129625028923593705,1481004571746774251303190768474697601946603,4753999269073820604872522732524,79197606894,281811994949073091083036218040371123183,34400878286054996355003299541554162,334986226631124635566015735788138664947,140940973044,145237709813,3644650234838908657026756776950,19982861662626053416401790695795479808386798584,281815159004971260743622292214492959738,337644439194149424428049649083057312765,3644650234838908665822849799166,337644682622688423273093138116352283647]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2322627599027128904572435834782440624052949264708047160742179289994905846207097485968405265796030583099835343162875398187712282703133435108412635478999703148191107795011388654140478233512999370320957961754267601652248146014596049356464626823877038889857357423314411292912254007327499578098721132815409695246186302380895913693570701560097320834159905069740777577937188854149234223041574841244106586244813024694073711637780130121151726818338661509537909296186697196231281412222698669919890367273508587218276157713478547181070321445488799456848217961576305725502954074032452667186493210657862092801594757982660634261886607850567530674508238731625125088172739351023363932816935513738088729826641033586701009781510784790341586353326916460274480169761619564764167969789129544734787920821406397091379657905816710821090145754467095863804062988422457409052588859316300323387017936870890592530939095929936107016234092667921849576281501232692884871737455238045210501523331303335458289557531707329032137851228639028548023960316142297493453301104102573948720572782556944715969781345217463133529577751224109222453151614809761605023618064010127192263701179551888283070110469171827995970707745120062294300618613209588767126234175587654055347178395064196272439700417804160629435510831935444444581518703316722843368717770628938261632950211747401751244356463384656994704825958175186492827728537898157952067163300330861278898491620870023466973726645034629026018842861081472503062730388055484634419453699418733167414547082942442645571340890977303996918607468971670215464606880562285901444266269418964762605847328268255508835564627831103817923178070587528131957270666067180252836341251489700751981701495749928806860149858810743991308746507377677748308607245101035563304121349804685135637777564514968168398846697247383490675292908415426554376293719305606701752725996767709594552132347726830762679816893638464110620795706788783291572660015390116624755247873979310945351303434618557705237228205453588729469761528200286142111227047759628206276209304307684862189497046354860019066132416350150435493058086170908139550234537994375924960425293366998217279084970014665156146977711012845305286641601232171785547575836409521097201063732046873461764543978608899430021180002299603136360362787363015086289837084706125329036636721236983124474433049282968193545244561519922136734700139800798145072505238239176308944226628960898589761270307857036029709572960747575321921045595711970830417995027407362202922047563350365462051299211536016199271609973114362633271864278787668490826291498000173661735802160365811335899122993649407478088266437999072512648100875164792399469355775100141306526646194306779442389494520247550707968731793316064457541329348996932515576988929365063525182049382062707300042658351418642286867368663358393931105025829045127959822425749441276711768749738673686385193019800860480894641243795426974163066556887941997824579641806530)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [24989711405599679413259709092336642,147387618307,42269670743487100654289191162680326,29856974738307892383682901658997768,146314007564,139865003021,136650200079,272040336582231908244263952,281811264772426257750606996552715342870,223676219365146526047015960,3644632100508856551023087981593,3288099320137791868688260273178,3288099321908733349556975440923,310722420152270789985178653,30506011848043778176203174583112735,2991094064391856910206391096353,3268289863133344097525284803618,2206991148294064896001969964121238533673771585601999574065,34401264525765547754731697400452150,26936109646286007343011323707790392,43162096766047774152942870219265081,186104251986539797038821883895201076282,2308641084901010426155525582032168899843131,751328401830199965595201289394025873053751355124290620,43242750948432238402841872903017536,289791500574969112473387018223030506564,63885019202876964196592395599251620372670736037568208871096114167698163620191409435469565879238046750778822071371,3723878398533908730527130326094,297767842154862020708585894520412968019,4575694797429831507103958144089,20991059122413396394880622495019825287373926023905093895410758847890749088655114533862569634266867783118426443742037663650908,148459852897,180786691213871151963536491380830639207,38944762046103104066176506045404265,337644439194159096572332202881644893290,311059879228909325849004238567654429803,34887794776707811614253449079100525,1481023850744702943302068360190755915175025,4952060006904763897976056321139,6780210604102225112707166389909115995549111413,42594189297145527381072347183256695,281815565128544398711162796566763541625,35374632025900666463176820036080763,7413156490676992773652318816648905511763441139932057381563795181238412700154815753692663697108672874819982463,244587769029903480873579303445681706114,29856974723800339286011030179058819,1377612573726014577452667119676556716020871,83725506942147299769180256454600980630750883475432041142046950079079818778638526662553488382747575777731648001160,6147417493274073930853086101038109841959578961566107299030551958688910,44542568424457712653901311507502225,200727545010123037155373195676716569746,1408687486448392713068984534490515014759569891918383918107174914756406718773559655063972705990907429622568780076235150826149700015255,2693952182760441666778899551387,3268289863133308068728265839772,200727545010068633427437175704557556896,82523053139767097156500842389044840072734534010390981368244817101655327757779847139500074495574574201779297293474,170155869668251019964563625116552664228,30830530399284353119650679734310054,2562385144524212973544580254621456925580672293425050345342265020703970449815116973440680265200150981156385816891227215019,2911758290802529200292499756205,2373977959347879584934389398718513078211760,4476666848432088471460024292530,1393924860663941769687174553444342836237493,1481023850745307100354381416260042962179255,1101580559825538042718301262144090851154053824177018042,2351395859370680933709958417440638025966229840760987519214272822599536270082335199342430681040937189965313179915308516824394724644031,38944454997077333451023074685097154,380176407275923842260080016913644009504578146004178115,180786690887057403723516010550748517572,289791419692923541869961864077247124678,30506011848043778158188776342066378,34401264537855543892709526683784397,42837340469862738669863241236419794,43486615319706200879726026239841493,82372746414469571830013694850291200742411398491997849680588847503817765494473332594169087456573529032663142339802,82973973315659673136353401883069271021419573224518379567489913992530011004902672355695794400160029820639317693659,45110475893359959425771834543510751,45434994447018386152554990564087008,138791064801,138791195874,138790278371,138790802661,138791982310,138792113383,41944676733798531495709248820712680,41944914447302065171209562179835113,139867362538,42269195287456958222492404841288940,145236661485,145237972206,145238627567,145238758640,81320599337386894543821428323488699514718184545349921594442684124230836736921167616446660608401572625826946585841,81320599337386894543919207542929577754147092710086922378511981148571335851221988011497350305297152653704835470578,146312434931,81921826238576995850161135356266769793726359277870451481343750612943082247350507377973367551988073413803121939700,140937827574,42593713841115384949275560861865207,142011307256,142014452985,42918707850803954107855503203833082,143085311227,143085049084,143086753021,143086949630,143087015167,143087277312,143087539457,43242988661935772078342186262140162,144159773955,144159053060,144159905029,144158790918,144159511815,147385390344,147384997129,147386045706,147385914635,147387487500,147383948558,147384341775,148457952528,148458738961,148459787538,148459918611,148457886996,83124280040957198462840549421822910351742708742911511255145883590367573268209186901026781439161074989755472647445,44867086978116139380684467528078614,149534315799,149533660440,83725506942147299769278035674041858870179791640169041926116247103420317892939347057604178079643155805609536886041,150607009050,150605436187,150606222620,150605960477,150605370655,84326733843337401075519963487379050909759058207952571028948016567792064289067866424080195326334076565707823355168,84326733843337401075617742706819929149187966372689571813017313592132563403368686819130885023229656593585712239905,42269848960903835281478738002482466,42594367514562262008261894023058723,132933509403897990269499990891456271652,127616597381139409817474135336864093477,101032037465407240665561353438248473894,135593912704869853809877137286362436903,41945587930209488362755018442872104,43162037289307330768059620097660201,8762595218031459531729811590747434,44542112777886345611356556604085547,45515668438861625791706024665814316,44461379309302662587322272380753197,19148456740462739700920826275927342,156864482255270293048355539223127790895,156864157617870763629943435240900662576,304677643984516255468393778,26286993318058866233089087030531379,7413156490676992773637896260667813052978834656036245812495984455139648455210962181005348658673032668941227316,37159692081219635016118158491751733,70047594940076596211936798118121888566015514090190040558596422441497753489799596716443428468580293209708652762422,37159692081219339868212979138925879,32291636424574613711617968346076472,3723878398533908730527935632697,3723878398533872701730916668730,3723878398533908756916214699323,5070913132336882697309108835644,3723869935610413541557664486717,3763492480381300689683561190718,3723878398533908756920510715199,3644650234838872628229737813312,2674044787859293618926168249665,4753961791930654664802058638658,4753999269073784576075503768899,29856974740725743914825768683083076,3941811461496542637806823085381,3941850147122770305940413683014,3307889435804919377075756275015,3307908778618033211142551573832,3307908780684086572792720856393,2753282622960706511864854680906,4991683760158784831759117456715,4991683760158820860556136420684,4952064842608042356492755146061,3723878398533908756920509666638,3882421770796710636236935664975,3446574990340905884939637888336,41216362200272439403626001102968145,5031297842006212819711761978706,3446541139975180761164048897363,4991675297235325671585865274708,4991683760158820886948710454613,4991683760158820886948711503190,3565412399737351657696087250263,4575694797429831507103957063000,4575714142308998702820923479385,215350837716757361802056456785755215194,215350837716757361801984392577199215963,3288099321908733349558586053980,3288099321908679299764377228637,4555904681762703998716461061471,4555904683533645479585176229216,4753999269073820613670764811617,4753999269073820613670763238754,4575714142308998702820921644387,4575714142308998702819847902564,4575714142308980677426222142821,4753999269073820613668615755110,4120096588261364548656664417639,3446574990340905884941786944872,3446574990340905884941785372009,4892646137836059539611007260010,3644650234838908665829293299051,3644650234838908665829292250476,3307908780684086572792722691437,4555904683533645479586786841966,4496476307207549781085215987056,4476666848432160529054062220657,41216362206317068411627154429089138,3644649025913053013600563107187,297767842709465202789816258641805710708,26936159182022499016046890506032501,29856974740725743464459209144702326,305742966938750860027394045238614332791,305740695368295163999969028906449016184,29856964829951874714095794441852281,4555904684271605314527447881082,37321971167507623768632019378083195,3307929330356966659838521578876,41216391921713714539212265485669757,34401264525766285732600836907079038,30506011848043778176238358955201919,252563461602398424272678468130918798720,40891843652658051479112226904380801,40891873368057206489992163032307074,29856964829951874786206165306414467,244597423605431251003163463579737822596,20991059112561842606942572185371934169488136396116097802116802640433571652143139187541325295763924620892476607031195922961798,30506011848043777960030392737830279,35374939035030261663501614721930633,154205296027628878716593712164361737610,2896650335649181557428597256690425469670795,281815240302981611722361493741374805388,30506011848043778176203183173145997,1225160758461483943025321675605075791975828,29856964820279139505146324918506902,38944454997077481061004461380474263,2896563935180329289225474785376220488996248,30506011845625926320801142173078937,19262634879965444599529985668410648443368989187717561075983272333876864778142116691339082326202502761510729865934718840378954636207429023,37321971167508361692587715123877281,372202987712335879953086845153663128994,2308629782974481707271758689476028361086375,1341088527779806512478786399002533896846022052727231915,3308021213146746178520291153324,297762730888598233683335595109912679853,29856974740727514964384231824332208,345595066740414468456295779262844568961350182687868191479559995765625714972083,81320599337386894543849952298320096505507544498020270632271966953864277255886173093102855611460379781527677015477,366249468343028108293305653520233685144333236802030736664444191285836128880827606483136493593021334134785809073281325357965874617,4575714142308998702804813321658,674797538627334732431472216736068378184424230970427384711097828809309056090772418407013326135351968198756076781409724,1269208223501768491333106138147081488740622198088406461,265862395022569459069324686621476656575,265862395022569459364706811967606887872,157130338340923956260304210153492876997173915686338,20852803128183545181594074632426948,303082807244587407241764982834264806854,37321812696675042520708286523020744,303081428020921273522829946884962129353,36997413005813602061590891610772939,30830530399283615249872336041448909,345595066740414468456295779262844568961350184391630246117627966708198163158479,253903155390880393044806534461406549456,37484250257423127868046414793086417,37321812696675042628810070742701523,96427563187681249660379117067344543429179911622976408907060696,2562385144524212973544580254621456925580672293425050412743777795739657739646162988408098927733970719199573268060914685401,3288214172222996153545508918746,3479275619725248328983523385117586881175983580,244591987919657472651178308204752180701,38944762012251852933385782236812766,253903155390880393487528392234463106527,18912333322331181515754800965945748105815397857,38944762046103104066194100110497253,353584951541336113086410922290035365351,297767842154855974898752072271423084009,1341088528850242282008256309796248373500797840786724333,2765983245472823898883226575496652369171950,297767842154862020560867822343540446703,163707363415856723432928767806787417432286672885234,297767842154864438117377160821046515188,30506011845625926573037897893189109,82372746418955623133321765683376325690281826469773435058940063092083743176574102406262335243946658460841558513142,674797538627334732431472216733581761987550290951088761882514637782559118278074468812519901492822428422858284988470775,2341268975356205881830385713793776831862264,51427706581560815724723377055331435151849794501178108733167102,676028851320972059906288569252874134024387739345398430205291942272638265078394490970735657624540947188139022283281919]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 6113907507405975082697358741640932557740977099217062546207168827735447819464040940328295592233709201162570145436389899976089861189362622662633986288922203335699210966630185030441065169867263062894452893563373024426817298026179942619806123325713031689256620069117920763688143176390960116766432476872480658230493905347929707943267719430020870475380304601552172767333314354955863677028657201807060762030634433403104800360612945246921573719726944426945747479215947871159171097858336586146746512575124337443510652829154344641776929702194312060187821076174509460772905732101653328796763628093958770830400333377743844067946248420096456725862771244547596126376392271358367429100431995338031079145512224378574438228780351328534724538350127504531446976917639333178413830818106557493649761423591652606610702465942829039616739243723834363659707221952391556909473704890693921666720854838309577086903247790941758839349892107371262357265545212867590887922729225930486458807039784562730731751293816324050070414638608604266813523122896480666358252365733004323965318935203187794160995327194234638053156199698399688534867736244119198473146296561248397700197782705888634889643181815065488131245974612237230906791122952309408600662183555933820911023364747486143952992178352843805418461568642137214419681433500375504172734361341236523729234637448315058707139496852104209619553030341814927813127526501636737224794579013950440693942262911287225305857392093660072742123356594822128096103166225352841724790364525760419550302046707276356504976009697046208321157050191528007928908595290109833784554266674101621603585951254166965160119496479208699310891446217614668215580441813820820225016452851403131170584271261141500653702896451609680358960720625469089285345793946788598266320193431554636956383727075056153947574937428743818075571256904728907901745538231758337877202665738522635471386494135261281342143311963600992763169653866443760942041613699274174805791789093396513649262521041728948343374428994752084854419820567356703907703326907152073537674097247905988225410054144851922052469354253368762706272088695197487277776532653288750453314381072180913347536850906164107114812381858609121697477619367513038543196768327898990928879843391593281769704106260185884515840708481334245427017350436270582167634536852736630669833897139215241055881715043655523091301546883468414361213681281086452712681980098683511845764098746329915809987814777298132490409605320802769922338678927898248227314150550758852912052955107319432326186517261975459973063895372506498885096802460730693650837851832350591048057285485991018355233568667342728698287549215452184010304065925109664123619069249280991615831461517415142759633044190765927800472924691811483408442024072880975002566767882841519467052198176334018888095032958017556971165649491958823120980079477629528152589219518593443308072023897990819361478229604426818024749081549359888044418051976838757310027813568793054731224152360361228802041768467772256620479405618202340855202727904698674334820546252585105137091016989893520875713613930896291772419732919777216312601114947991482849356864142929824294387764956430201886277605154629568514982022760815490778791902184672869090517896526561572466168631071073222549413727407649187515852420096240253942012406471650836351542322401556107056476302341745272138721825365838989812329798534361632179181010982745992831424717063153005458875518826294607454637275117298553214224614749544075902009229633759548155773254619087047725217545269317907388392221658720369118725882033025726599186340355330376888556146720358171631221802080053984062263304299610872472857990957148167574814238655264213992017497662632785560535322302049700767113645150628790621721443866850797413905315116106265282371721078687315727034736918545826099804911406364112042382979881890567596627159614010980336751128441388183663672757046442596185921958641548083062388012283371780889861519754703776396108190376075495118603912828106446187549135043432549799969127932453173933285620212594195481748032789051784072104178152213657871161209132763635896384118247410110256366590319200762647414435634600727266991802533080360591970150537860024297929179167246059276171207763363245590362847503607977292930736914017743813483509361445303006195241446028743443165340176305891025914072856812326180)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [82372746418955623667326692203115404215061370854822778948273163472611480504898029101709783047526232802208459625985,38944762046103104012139907586725378,92450505738058121484410518953303835804949174556168,3288235946907562943266064569865,2341280274929994897358997897899396608464394,3763604910925408855148904453643,3644650234838800511252675728913,827662429935830627035611691138165166577170,40891873363221060489695665292318227,5527941436736179934889345309511684411302671104336846651556277991194750698834415652849017836341492990601744748173951342106,20991059105173966445105168317603617345077297740630145958877064668173497469363621117154628801675085833293353801977376580671042,56692904446099824961986978998679688833049083526151536946345676092750770452810844402014164319098634077027574321009902910345400049563768896796353192746440374874117714,10544838505996790878585371873455051089480949450164382471793,8141604095638547892120304075643675190909192072249525737086,40891873368057206489985562741315240,36997412994932236559293681844328105,26286993318060046824709804441835178,827654452296136916291859421792178618406576,69453588510943374287975725254177961576125601359066441055845996358295413141259286057211584714052310706,3288099320875715681430851163827,43486476661956663344217073532376756,41216391921715633288841700593538742,37322139533397595678552304642299576,37159860451945310204367207345002170,82973973315659673136365633548250969043086376356658434178611116762537896469878393746903338361063171005765795288765,20991059107636591832384303304734843750382898021209167759560538217788427345825533211578628701363531962389048607580845865277119,38944732330706457938591391767598785,30830530399282434370021246505752258,101248867491562818833801255342198914292288746921722165474498243,372204042546194121397460360335843202757,372203474559489802933572223882201470663,1377591306727119115234041018076734721627848,4991680133381362016668612302538,37322139518890485843187749662103244,35038528731028451527803516647825211673471594103506379663361065480060589220092414760495732276136531030051968112710510385927887,281815159173344405303593612030386640598,303082807254484882779267842521732224754,750417174471932852887339611943128886206245450067557647647022552892,1225163417241994066515198827903393179899778,29856974740725743986881163159967621,303082807254493345407687254275701086086,5031294214637899650934769096584,2613538739664294927456111094016683511912330,40891873368057206490011954241607563,269408099156990343750078204944663368059641247310124940,200728924837970407901520284693912000397,28272680707886882324184628276834717780083627594612793738782065622969259925,4575714142308980684023291910041,171958756179495756605932064584369116866778994634952471169169515189395766096960858355161269739657417064260336616201461884835174344,353595011675925481313622101479824365549,568963797515528647426225304318579204343092048208028489216339594307903145184444302965283974097588537366515,315254232085264226848120555384175212555569398264672822945882854487541300440624542257299472089346875140981689726113789,37321971167507623768772758745552894,32291567099932413532164191464560639]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 203132030826220528896468824051522138863072185899254181511100110606352069408832981313911364859321666517857579020953230183731414035042172954994804150167654881769759186693804068543948047013350079697529218691600411445766607364469748401121567994135491638159942372123193030906871132062003127787794835818647465205147480128773553889950155769800606223102480426296230630253658539013569037705887434917405095705281443934348825684156810753977211995985402309856778186137891571335426079322194833692842041344057262667502975413368680102286224223497561005605551130994503374033173965695386301767390008103782170938735210546846606594810804179917459200018556525079421848563542492354223340752229475283420703306496513951150813323842217809791610227771555558339426342196609321446471934842924838496989612981470788542896767491753959565210672223374959969121709403300756132071989727183852596368453119036179276154093011053908701220105687078434828106682938981919517956991203273377249488371735298203898101155224345460853381256348759995893281318371352262290458702838728969027070599344055949300731224924577886144540655655617547531941196192495609104293711508655248892771042081134641828822391229647640350855242403212807381676383731309499381166273710132292948403396117063139341700398363771935363568016129178553286991477616994916092605278790018784685385305904203079752736506489619533397760763552766075447991150780723323298664428008090006402894735622105331748732471919460789839805587206667792039209719383218193424080974174367149405080300403192374868031905098976634320359962532019162798902058104321449252231991897175631996594285339666006337016930493734908023109407145807124280282480285698682136136648456253830880829664030511550172919586622383620582385981002359554774518319824238538104890113430498235098251535983253136549876848242086664864036105003923794674254359671623738661572869262396806059469522064899896617780326809751892992219044396555041292752875911510759586907784034990655311836341807964501783597923731634062528986362674279022903991586823123794826770578981339611821550607284821073091633975389952930481472220214780126061591895736530308503645822361716164461160148842661871789553794219548091988915238890901860285786169361961218273885739877498811294215177841831867109454590206740651061876935489060298811622469895999265874347321275845620458678345960438088898345356964204216306506856961489630143632350334510110905335463721128300112457904621643244942339087874741273035928593078191546518558641483572212284487529059166146544729225130244167824208886927279380260723635264326408105007427015733558517802578476133883484723876649147737633303336364445931842755188386133561791150382049063767831975905585574335283755668415017486515057111565392178686824883737196844590005802560534426386890882683855217345266190872156621774263628614009248478893682242548934034992293959664919956741510526339282385441738335775747749666735303486778200538681488872036181067855397255219009434842957747474501330991677384053258988771993587864955006374762)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [168821191800840131848027118312841203506587338119169,7413156490676992773652318816648905512315580847675302484558575650220574736350904471466294621521674812723927132,676028851320972059906288569252874134024387739345398418686559051169020326938058799139977305395339922879727355050432635,16414829489969283978913743081716961676645406884,3044700021254004619758104996994138252679977007639843691870356435711992435293427436707702567648484908664698784311576707150127535593638,204326360589841833817961397481073646494980847986698302172859751443236113460491089691130215742223097019728665364924750320292169730165997410472,69453588563907305594021643593576563030162603541019102687541421698236506573928880061208301307489786077,297767842749079284194486322639906281695,297767842749079285079930038177964759265,30506011845625926573037906215737571,38944762046103104048166506657519845,36348613544294680262263128614476006,297767842154862020560975913133717592344,41216391921714895419063365491628313,69453588563907305594021643593576563030162603541019100129512142955582848500932779878805346402500188486,5467043063247482092334091999559,37484250253796350409202527539337544,303082807244587407241764982818158680394,36997412993724048717548217946085708,30830530399284353209722672281721165,10986197228342924286786952164920946239588656634132868372816,41216391921714895220887385137387867,69453588563907305594021643593576563030165415780688244253479749821715426585016317995756011156043569500,134470283546630348015702813886870229444198434118032,297767842154860811782766282090261518780,163707095806940261822744489964713272613484205709813,166730990052303987533606287662054798673167545045916609690721417139424797834539082342592852437524153993371575493001713852965980766487625964031]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 162860553934199861451029846915888968577486136153525715680940188284880299628961242619672315247136581237888185174168347193850818478499133596572271679177837928971581091578347013415105384832538793629917660855221649809288844550180286210888350562293435727108838691495426914284116887397571573669953222192329134296165788109405290068425699561487618256815598459737011000197565308962771433417434992461936709353451483457170714056338439696450979469942466872249384729242545338419451310594153559722635767364398704576993463172863233636098948071677148365669627505830991937082030804109365172176538347154312190715503143619023877949157482234053451318531959487035721356020432721262298367207711961171338419582030422394447381872187264360295186209972511200723368553112882317525298113287232175051980550545663126251252678092007214344916320970708441618754846108903698102847097177278093859446823737935493498051752116962521486822634064693001320762977283957981681651642430054152856297316732985556323912980037803984324823513332930133042022000956021047477092999507748314986496784844720878651656861016494253345267741038080109550608844179789146762722650784915181059050822228824399338606408523857491472609550439763004231986496206138754139383678480990789337832978992145630037540059670630037079563175317861074773751515469921903792229923707106482005972984266533460615187285232750466238796359955036428900148220250294357340400820192650615158992244378511186977234611550992787054426696847954934577075593593576326282028765558754335660343295558543785441048726238256515842587277007388615046089418192868156177023438928107065833929588013768895678817185179440904876303192975755427963183700010110019425735069734725233860977169216723097398134929698833659105501687357402825463936121522113412369526755981309379577058806473728717127143392849094723466017736459461719831006735230408941025525688404472633191654209810240450579477837810280000713160967483964196151224002709672986284379056893318514710059326337461541966142595089114088993472572069745678911596565295562330252148416728365825699019134660570157461684882413138409640648388306893833232530266366616947181503758439106768188993180667951513029326159351035442413323164237101220743812652465766371705239133139091142151280610949797694364575546108413853859030426969773923208691755174142212361221136800853283218046021647775857891940230208653062948226074636606474223218559753812621559927731189326586176863701362062283796490795919002353835439169641362850102612481000692310729948052175173243850085022796262877088924481053346903601714618292353109473580990617810491689482286656712222596998035419069950063399584150450224596255929246301345375275775406192782478458801591148620378174028788158324249341299117866191747216358543763723886288483845832632356020468658039423632751919476753299133249677970590676080390818816039149274970328579140721153255966679994357133)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [29856974723799896564157659196332619,297767842709465202494686367860962368121,22068687851214777970012093631699578,30830520495764334128664042811562620,1034939117892732814148443254439272822407916878222094912104556195193817878930230682800657373821,319035490661869588472099898061600168574,253903156014802173877890101112394947199,38944762012252443247225932884712064,319035490404372015524014714357975718529,156864157617870762744337563727712852610,446096283949101959950211717,2562385145576396802605294456222154461636130589334914131952343516317545746290666197663113694220546966766668612195697400454,2337505251030925999026462628489,236968727547448260767086522290024252662352056466834517009813838478,343615741612568149783125404800753408656,180791640716103037802978328794078911122,337644682622696886934710375181049502358,285803329829580036330057194135986018970,297762730957922875883280852911151651484,269415772397458143863466829732639541073837354066746014,121319087369427989526499044688662689905019254315680,371664838839357824815993140167315242457173582473584420245126464841718847461405563902082860045325569901833295085568401981827029668,371664838839357824815919743725552323638844579316932685645000504670564918634485376139268183598463683665482482550151747910754212521,204715715923878005484186006542571313834,200727545634048443732645679314963471020,2373936748168258671530386697252357323496109,157129178440825475785569305188822543174088672090799,30506011840789780536655439535545008,30506011845625926573000522282572465,30506011845625926572996116450417331,281815159094115033863545688613008448181,30506011845625926320801133582129847,1644360053834293268931615558167771929418425,10985832063388087851360011336770990854341955244258541902522,180786690887019920529457664759905524411,22068687852419423748623281525496508,34400957516636542958292661924272829,42090544034732784305110724669764953647381375540955312564997084743212276699853932559626089308469855985783600683711,354244615769565360657607717522465987270,360822198839260166544340012300780955482142723466711426099059630405512813811864554149074202443390296696558783478526315361900534472,42090544034732784305110724669764953647381375540955310957715728553608919086228557934046976551173910010967156169417,297767842154853557047076814216054708939,2308629782974481707271758689410057663421132,1041742300027648121659454734575142978405582151581571791,1708154090536852597520946997919289228051182924467634741301172970719476757297737105493186976279249860020925089511921943069882065197777,3723877189608053087101741963987,2562385144524213000421517160755107452270024127123409475534393335068584891373834088039749388397339066431804929011609606869,3723869935610413561348873788119,2085256124882482761292313285200930889470046772348198492597207135490307450014580920765272107517080402077114058439626992378246728882909,29856964829951874786206165037914849,344805736732530969027467056494714500279348228431505920532456118222381281431727134081577128086898066938739165308754659,353584464694173729691511836379152718565,3763488853013491957046961412838,353584464743682867896637870471059151592,281816538377193826839723596556755278571,30506011845625926320798934558874348,3723878398533908730527935535854,3644650234838872628229469379312,30506011848043778176200975827376881,353584951580955029456525739244800514803,22068856289649154070303106226592503,252563705030939839788697532302248221432,2901971894088090981360057610070732805610233,3049098175319011596558681878342269865630460,37321961263987309521768161523145470,287035627364585074915766435255921340535910730791988736834218190481612810015502811495416180364467702704733363729619159844965686024,24503042582760059558288850816506633,16414992837470811285772380415862474390933773069,5427436234807343818367428926222,20991059103942352569164628225514521352319958854429803161320323528133493886474739629173167652369736206824585906244087370062609,30506011848044368562078928765491987,289786957275600183955413381805773593365,350936555684355638941192705867319155479,281815159173344405303521543444453661464,29856974740725743986942745207380761,297767842709465203527830141179799804698,41216391921714895004714603023604507,5138005863614841834119961507539667193283859318964271357143033270704213755643134513427423450278106545610922782,36348613544294975356118543554845473,180789044280397931634582743388680100643,24502874167286566609022247913331493,372202663164052316589805480618274986791,29856964829951874786153388748282664,22717804256813466701143979221195561,43484089617517742749910672974078077134029203807021,10986197228343682724466546440596937436988037650616274918192,303082807254493345260005092149665471281,82372746414469571830013698332039596944531155225791689516684195292485706755354893983671233678245257360611716733747,29856826167367962137818615895333685,30830520495764333570149508827224886,2308629782568744379888528384419723834825527,19536142111303805864446787295407562501240734863694317161861640671499638560417325345975909066961583162367681651198350419480965594654808895,289791500574969112473224703885473127233,20991079307323585645392306662954516003135141747968293724340673289025826971501178578936033405395818027158725760876445568179010,200728924847881190183553204987296684868,346274602856122751956330644648507906885,41468604950067456088906,455767690506018993347861325,2703702151933648721566110948174,978837905920211383386615301762584805131322268883711177563619429812243939379141126066396649860759677934417,117846611018938544692782061533102217581363771468828406163735208038737549291732612092970141094061906773,167502038204720104756529083238304881495,281816538674303064078745417750848740185,7798464258163324787593984908804279958921034826934566949990652851553016748935919631312977921767207978320108379,36348583901434320983144962203851613,42090544034732784305110724669764953647381375540955310957715725565203803009350782587705788200207134971561553009502,4660955911744899035613331380120902538492275121076180113916910383618610143312669691457663040158228070355016564,344805736732530969027467056494714500279348228431505920532456118225379187022157626682770291202986273963186182561045366,4152116482333012315984299498422194794631201527742987324631148590078864,38182550829008197893416101528461162076705676549835227673559883742119286536848472439762895776604075219940274183105,3724019842854803661932585556930,297762730938119463065245336917692652484,29857420400348812579478538015906757,30506011848043777960030392468413382,38182550829008197893416101528461184312406858934867040404700490020822176608040866962326203547096645343235927022547,82372746414469571830034065210054545603274082948881943462199362187754424856979693998662631269571162399724976315348,61873784663385556775542581676646777300167836805636444274432983,20528027078168917554628731442338777,22068687851210498055109441380162523,3723877190198438969444136557532,380176407275923842260080016913642238292841713469856733,30506011840789485172573072236780517,40891873363218994166107038874835942,40891873363218994166107041290755047,5877966123618708124673483716254079953046857996860332274122132233690088,38944762012252443193167342312889321,157130338172143902267518732275659071711016882805739,77112011029056185399472003068873604552450321370376561423964501532878558682880794762415907006354874265694449540076,91719264188663427877688458549490749416556174777326,35536693226277636685843594380778479,1377619888455650714951575841699042837568499,45284896249742786081664205255299821700676874468264133869758125119115647023705354204414695088784342727399483703616180148345844,219332924006678526883104638174404877301,297767842154864438560044946779058641911,30505942510102213065038216379014137,204715715923878001794837172006498737146,180786691213873569667601768049503640571,1393964740505998214486856686663510505855998,904040344814216246511890287541567807235314452946689023]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 752011885620667684008042313899054871359095123598875242292120205425239714543471227596727856984580443362456653000414879171055991956255257986756267162056810436338923985729796923071877010740440347541773707813708755203737538941541876318015704997444900075814425032113948071034804458298666136432098245039716568893420284294760229776513246789257209006492212123673324853321839148673253027306251590043920404845003469210266539915403159734702410167704538905976810618946756331634742786276304525665553450384681739818518391712468483011552448470368864676709665014399921266595178525523046840599537683377991254588475895776038368364730135241595777118904335563858164357095310132310679593528765901939031343021187542120576212621017106915103524323551337056997546172557959052115542459638238553520137119088053049577813918316527956029258415523132925304405923023424880879517801396841458546631736807224739987975988192787044599443532395988664096270290950807058386707045375130467656003063081702964155367837435090700323807347700545678825909958088249390302908534334881056230163190031618445559992937431731615900099465708402931983284219379303252866791486219874262248061839296557935477727809619364319523071900784934198337573687356476154857614465111271042574951290772522074853665065880232402978215566632830359949680945886119554534233316428015358468182308603644265400535981172474273880372545731039148097057054416248097360207030637717475918241499928705155045300430257660873641786578136799659290910273670568706317482794598942432958871398545479876288703421190022242177161229167907297572285002919907485671560311445610289094946272843847322389597377765323157395467797621609857361305585711179571739325174738949124347715120921663748514462841200041955949127346770341894431608207850345930511183596924033575576048313133529834690119703471763135035193738530274254211146069804682953594170428432414103612524234239732173507567688460750666421553022256968592020738683104756052521590617331428715699745753404349945037188996257060138433089578889647794344740609723189322022215532039136623832741290963353608736389878780620603618520789022669142089777296477106008304287487590626355247203580406012237943821630837995639386126680653205513662848070355037431183497037164228404001053537830055606674658955085132731003895499578944184443368543730776930217901592041594427614514748445309957708091862302074662799231096584857164137946860302181139736370862384489253643902740698224008869823208314886236028822116715347039454201225846758278442895741991628794242380161465624624847581593774785538051117273374796720339672570688332616070146217886755639889123205318699320749893821647304967855834879402543020921113832603087641904922604608673913466465732881594393232358929549048198893156937852399297332844217117185204879695939776085433941329617213119597123289269589277470752494005351808775840389683456958488188186661132001317233694734014739420842292056717400149848563616383984416567815281423579324569723446523773598238036844385574152417253225002627522071000139599692300973815291326372912764501972268427829335539745577023212854855363790414868847399091361688517781622280106359329026592549420589215638258362877556436982864769461507831501528997683735925895774258734412875820851452353886104478577541580941014849811461193763009757047670807807300492052266199961257971959254871860401952821522093154697512752914694999361907954231038363801885875788)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2901971893439053865579837921443282954591238,253903155390880393487528392241174223879,2418041470474474312179122079567671300837576874224593802298321821514672971957687068048431843297020455408696995232905366676721350319112,295171077938778604965872318083418215404993161969153295737071882861918336772967231353190193322538120695014550050942318863108381706,30506011848043778176200975022070796,281812643986184034713948628240204831771,904040344814216246511890287541567807235314452946590775,38944732301690467236285229141335187,40891804034950016888066559675473238,303082807343626238195071916825347628377,1287211729547928504647561370817046115738516938911128923,2896650335486922270927977336381814061735260,1644360053834293272560606662344696660434269,11062503686205093260427672151650747025093369182,281815159173344404860799685675424423264,8478221253777267369137661774191645700210644697151664855663279411590017325621737569594546229189985,30506011848043777960030401059364194,30505982130228837633523022038736229,205433698443597817993273775345348508373395062150117562840741720380960604272571174774025642246592048601024872911563803361029253353472971087211,37321971167507623768772767603924333,297767842749079284046912370050229869935,200727545178482882498184913062997466480,303084186616814807565170953410467601785,36997412994931793837440328041504123,22068687892318255800852101250424188,4753995645838190642141626113405,566442021587270072847430822592925922737980833762675462471512188486665543333670946810820969513197659743880579215629694,4536115777825355249546074103167,54455112777958980427136,37159692092101738334143883918810498,8550731804208568873527441176528550850343690684837651435375539848815643736546990957914944291973049465052437891,19148456740462739592814643741040004,32291319492581300620417374741437829,26286993318060046896774012997836166,203386325559850936588295129537867521415,36672854840491326993900825301065096,3288105366537777359709937376650,37321862227575093261714969347923339,3644649025912980896623501024652,3644649027684030461684249828750,36348613544293942338454814940208527,36347989618887069755918813199605136,36348613544293647046421249882332561,3644650234838854558846250687891,42090544034732784305110724669764953647381375540955310957715728553608919086228557934046976550878762105787803344276,42090544034732784305110724669764953647381375540955310957715680660199906880723731612163481044501688330998488604054,42090544034732784305110724669764953647381375540955310957715728553608919069895004321841930304931928854242282020247,29856974723800044120025480812862873,5199430377267353556949168987546,32453905642403350847595833983245723,5556111869978225804651614346652,297767842154855974751142090884727709085,5120233650661538181613068164510,5437269626206829298261298421151,4991680133381109799695511461280,312791155465868750318029108425555964555191722330922135247285290079250238603181453915509372773962751158518871591329185,281815159094115033715935707226313072034,2693952182761000181303219723683,29856974740725743968868964479966628,29856964829951874786153388479782309,34401432943640363051731204000980391,3723877190198438927662693785000,34400957528725801118401359754042793,3723869935315211555790528486826,16226640818596233474598515771612587,15577564092362419610404890259660204,163707095806914341065451069378168037565557275631021,163707095676245912167810699408232620657322509999534,2562385144975169901414099524503759635085198170523033023241862019412620904210880311925479832599405284820449373981543341487,2562385144674556450818501991894967349281291886272664151088117689625642159525588308211612657344468013202322566656901094833,204715715923878000761675388690687991218,16414829489969284127477428128339126327112670643,1341088528850547207576482719795803471126791082954988980,5308116408388396331776202835703656451886128565,44708187053592298375647662783231651018595305097332503906945349097359098139043598174723743607773354651082424373377209578134966,1287211731689061386545984753071077159515751818330381751,993848156205877428237179536917616913653569662451260856,45367528243376085886427193609243599768667089976243806485106175806731130908876353425132611719424242328788951460107422674296249,32886730854124797821054468377034102546341315059130,4287251065624110573453102561147426436898138734908970398557977145378055775690628805776992306043752443838922385245763378621,4277164151736871524390077715798976034359325452088181111250130063483937691481659475122114668749606803934946034485328715199,119487049062525803636061438203440433605378648541998315491054535993545014041132144035387775976829197762,116206172975351285749502684862764001557348894395658496836415880083930084542333080150552506211294617027,55635704398676391730628,330041766593454182076882373,37159692092101738298115086899846598,26773830569670458164952863059582407,8762981469831269181649889574100424,3644641772358171295239509679561,5546251880586926886283386461642,312791155337428339856335941337265392427440226056925640271503016520398971778890451779354916624015324720185992145903051,5538237673630682003736393752207084129827047384290476758138563849316472621796094650401480756490852403246525018846064123340,1796775313462710492229787414868481536007629,1436882662589568637706964861968268543740960822934281678,44045416305794837118106820575320496252648040369196256812472153254881284563560434764254507857367944905585757045057950010416591,31072737647331994195167918282761140010804634874287225195723878376041390161043764081281657581097661320044934024165313745100240,3044563282901056126135528965849126352274151123523692355657891824177216389329809434994240983167801462484144627051590582848679084924369,4753999269073820613670762749395,566442021587270072847430871484772504900757600195166539266815469757217559731612292592008309576991956463221237493112276,344805736732530969027467056494714500279348228431505907365607223830149554252607050159038791859503214958512329002687959,37159692092102476203906832300875224,42269383506331905562609613042523609,39748552508659574022237108787459189725383364835697340671329073866257031381922146661859546900009064289254200059591135347187166,366249468343028108293305653522147863280570288154089293896399711491827027461659391404967014754554989416583568751534360534345424375,44708187053592298375647662783465315341866490253184728258837855406717166423223605230997944684217816715490874723771460662435320,5366805726785836198421290257621125288237429020027018716700334574116289823481949503548463805965544943935481268315757846015]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 596330404575818261453613852275206642235066426464042120335275578833647557005746363527063455786587573370302923835180330508605576048246082379400850213413414032340839658950778116010098375307360025180989971157200822106984845382326689880311905179030437842059342266921437183080158891487545201421428452478521942508388372985494089663302390040416860227508240476629086502556467022119094465917215060006175476920407803968177806974405602724259217314065339117105808465715661860044756997676405174001665228637823820702868940259734167042817999828176327634961971906078988638905057456271342897218486894541544199795741041953825258448307271677869471903969565261875542242371611526732454641422252287809952221669613345805363774285653014926760236901182922119339389145472755631317811588130716864730000501326820044981850710274351918817884960449600725983811600662196017766309180120452590150627195995043117822984682460439836482210565441124532213551101638863361556561089465206871447872293335388309746362710160452253708646266013979520529193341878015976392038425859242280169347648324351537525905786880687662905355182028539468163304182904805681738779671792041996295943032484253530741988567693235523022753273418019355726188305355337529406947207697641057375188453678004700365551083063510625477319183525576825944836771750048049384000118034399092534839292255868326036601719307711395661330016007058493988387391044983167093260710999851201954381114289368977403030848523800796995430545180832745537310731606633574884705787713348837797562440189605630834773682617165060079697281302217624076232689504679335190837734511254628579965639691300525286854848089855135360885078553649611468586503095145691745826250897810290666985276295243024899201380848002243925730792988888074415994628008333384753985922780286321116556510449263920650279139462110791873418283800336871030806343290798001023642209995250934612806585306926901207729880550095246425051572401260776591398567871150328629609525527963485075849718537281861261744027525347916261256525240533573919659428395381658903652269888137927619695502686400423187100960887421761502996212715506091947782827470158710435348279294841436931839985118082356461138299134073675858228226459165471260104274007996264198510356729404645186635227374508612342458444432702651100736582774405315142014349632928100712487803057621029052440371940521355890389113347454378298421343891093438040722929745249900936751946591965293491909005305869741430364289050520077471308257179377459123334194141619041838057873101839877978561518553635793356586003740610561615678757516924082779320975466902771099893055228826996653656776766941712382597700760047903680722651155848483673876833299491181379096359607776901307448492435581563903492331271632189087938747176083278383099931869518432896234445811433787017717593751629814057535597538120736715674703694164272478453257009556861954639741530718044988752227965999082769964079309967330765724166625604464010410680992797694640551390470090599120078212862252524601553714692481239183514824675666712009854117287809751958109719789732795410840917870002193868902653662723360385216884204505178909332870055050379091151011780808681357471318284281825816727396122839013094997510242247331398862998144828645429537790574288210619833002804013040064234792765339981664829987298679131253687352516656890102)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [371650791369757827897403420295773137633751057823551011623260074810042888917469120545996196418876544649155410461354917051068685891,5279133646005376947520297606846,344805736732530969027467056494714500279348228431505920532456118225374436784964483057900363227193903108305306825891525,281815159450642974103518793608595775174,244591987919674398055284643804702351048,303084186547469613035870263197219167947,625545331550394435723434538453209592112972392524155414405739518876501163117672927834844249077964424190761777403895511,2510051023758872694104401504627316726439647,568963797081648126644099198091498429442607905941338622352220795297307122527355486038241393127351625293537,69453588510943373013025154173882556120908922444186809251286383661851163803778819571894197449492897507,8458991859568632265088643634200631992682531722039695247055639193221962182288026457513785709961105510053813989,2510080932200173278900439262844492977544938,904040345572790037725815684016616482986428676125597419,591068576128544786375659087863699933461078927978480174803497378023060625734448567654830382186037968920979622403874540,591068576128549266411956124672350424411542453625430356984553058217513107737023989791783731955392185447500263465262829,69453588510943374591695605360215518739551894918993692002113162350368650940781443611433545345095802606,69453588510943375320285368269398179172435412494299954306247038343144183363393400688040729580612460271,69453588510943375320018574249096557466977138492122141185534051515016082703591984848897458939724144368,69453655358316969602102027743634711117032394639987937142418707353718692453397521828808153292976791281,69453588510943375320240904107131049753392761236056618149631382669032577386802248975781690938830724850,69453655358321942955912574149009084818008666197021097473487545387726221155798830173965822213245476595,69453588510943374591651141197948389320509243660750355845497506676257044964190291899174506703314067188,568963797081648124654806148693593205313611726881106584230439765431442400363084574768977452167626380910325,69145754588287343090548299215343823677263555897701724861204037992585078803606163339303927767555429135187068428022,566442021587270072847430871484773294184105624058304277785468978762509728220925048382834537879707811046036727870365431,568963797081648129628402911431672873705117836581051316086109767019389814936350653375736678794669636820728,568963797081648130622806506175555674752598357485081813087535152103529620771145539459126050745443955089145,37159692092101738279995128829878010,568963797348654660246361428134115513691358977299958627857002931791858865118709397982472782969564884475643,69453588510943373013025154173882556114325297276857726092390964969529420621245353906366095203263160060,69453588510943373013025154174103452455444753112592855734486663283677063281484056811953178923510111997,566442021587270072847430871484773658434522916382505075184576508172304723672207370658994772594534637090590203846958846,69453588551686084504215610595927044686057321786342855156235890743124520417694577859599105955540868863,69453588551689068443634069315779976979546202711383457893140674829429163201555936816581181155794067200,568963797081648120675977423803771851936688806557779857174974844884836004887472379289179622357519472631553,568963797148405875628411813028127637407747024797167425754914667671327326619164992711999427812794430496514,566442021623999646874404654215201425002356744287283640401508515168586247994246953233083346431463250329097787058265859,591068576128549266411956124669365574189174807194673642544932549920974075244989147337862110404487559587569671361109764,8440643870640544810857449297519361903048428966876335984102628673274365667560146498971690016852967032000454405,69145754588289803814383647822605904975962388420634671720532874574807048710986852513001170889387402929147866095366,492563259969010266074314492752427952314735736357804553610952219865730234616547513093779923741358621806684264135237383,39667998669181374163687561157731614804620704277469507684126274537118945185281050181226287230412834341799032883934901376753416,69145754588287343090548299214979521385115253379248775993873344305406909256330756972096523263731749036629013143305,69145754592773394393848221904159263915431641572695593250639723086481695177460970914719511455186013145667807059722,591068576128549266411956124668868615336583846376912066106212759978781264888863398243854155453748117642543674089905931,72151889098723901659800457264566355058889487390069609603320026993913831705458747508473410355398735126935657094924,566442021623999646874404654215201425002356744287148835729248682939606301040591364269151901857359646075278489708240653,76360514105272758267000447322513031404498378277308462364729391568565233098845861615261507856804529500880457801486,76360477407054610804178406494741421962515169606424470477843475669331975358152876623935311738764825131258589847311,561516770812711803966927259887540633452369689493332179297880924876887845224386514522200916629608465011056055729364752,69453655358316969602102027743634711117032394639987937142418707353718692453397521828808153292976791313,82973973315659673136365624098927277937937183885163923176895710359538711677549089578488603719464346104967794368274,4660951428153585317336566147390423796759203065094885276618075622609742551916574875273084316282695744846143251,334955235183432349224397296469678596828087340312626913572176009651398822643212882813902866229165304656844157207289620,2562385144674556450818501758214343314619136423318321201458344125751627686402999692655530969103932617273658937963890974485,84176427118041242914271681121136591478504501767522181783420804135778912325168454178243798224389462847907961085718,625545331550394435723267664466028271012785281453360918146786182585692049620020815209233138161887811647791233490853655,566442021587267833102688693680563404534256758208394284705002214697598986559175008763923788029278277916891495553670936,38674336561840300349014656874004965842234377476237499088376417754011906967144728642299467795561830545785835706292005427584793,568904646974549207287682675247100088449824567190958915349346950746114417042106137738716992172067079014871500226404122,566442021587270072847430871484773597726120034328471608949985849148612274605894433448836216198189905130271347453304603,561516770812749880994642775878126192487804903099378971015071293437297044639405432459068908198753133369138140581830428,4287251065624110573453102561070017577220605352724354370443445954611697120647563813100587261028698139454544669347365887773,4035078225666132099680784324631963857314984124415671794567613373240461607779149669698195651847590701095210892823925727006,39748552508659574022237108787459173425613623638397884273605086448026750070154419524791779782249714887845111090428438300958495,9321347339728346025061574623072031201389063401865525754605261340770357232999291723287805148881973491766763296,561516770812711803966927263955644160775396950337797359823499176644191240672669062490265688217777665679807858755084065,561516770812711803966927251736909747548557585384311303803811720920981569458274153833586357287155396601152093271727916,15386816557235698170065789170506994348320013929478486578491351761474138810910403276019450041704237,75439316782,281815159004974887521045105129060310832,30506001937268728167679700815879985,676028851320972059906121650445927858330737534463951993911005697391113935765828122042948104694208955495536013699292978,1481004571746467187767210688394810408148787,36347989610424589054654002088648540,1032623221561869611269259786518563200343901474543239704893464532147510041103982561630070583744286355988358,36997413005813602061590875504648071,68034781072853395578780,2510172651528367620897641318420469203607455,69298171339037375495283778608159900797976993759816687726578453174393077304849121566089618209005291587654249455587,360837156390552805886223876574132835654490489795614750234928735666783600797065557280898775749342652185879515906438555525726707711]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 151509118282718715485058986568405189370901039447123637926249388365017057988369434900216246193378458547054728843280044547522694796260521375715324552012791098888877075230368019917642421320062524889704236793892066393024512950182701462255604646507301984779898499304310303039688522313964728075437486837857534456721887633596660492411320064217056216952174362598708046426476764846553871423093155825382788116443641660631749445740719129339301835106179144991075870414530128181291861931711705854578730450759656201791285306058322377547228680955591296294187747948184122130242089860740904526111858634727065246392589136870062178843621237126539142768393392379687912200220495938809561540791041093129559374584316195411498199007196567937363156177162350650508435076542171219066216692419825785966113444266787463698755938325187177803205895807163490797056288675482179760040664894689550183490089289024891724712696245689806278209464141130529671597048380086537699564752803987304490087717627306511138620310851654988900540788357291349089470783135402881187285540209438192343712171293933605815616298887840626491858032440829958111872643016062714130269937263719890244250528011189906331720448198258916590333591456571558768336766267288395526208849609909947467446620776475074830069710916289778115157930748346396790537814868334580378410611963382847812849966514605930677522325271532765670114290137367554852035834098369439284759978049865443292007506382472315708585950661238855504231734528238920353304410021780015077998675227932811965491157712797416222741592986202928700807010813650277167913390731322131227543810839574422588650420677751271360479678974247355541749946181405961826483319234583093865181724216050854842061911382703617954520817917375260481870112886040539515136578910606121056587114260376402187972015226106096161882035624152548448125041957112906786795336874634512136985914365964452990389471237464590451833254073181672202026536516288975139206664852333806372366566180445614907530821981330751059734412115170331670971629939358845756195932905679052084706340413843198118433293933078728008073395255549123433640776955734456735668608384551252114145125104845757899784476643305547557667474725036651943839512797108089980300816430135832442162037439798313580889196887533609943220111123823455707931986854005083508742344964135738374416718725296497881105474743237091199345348446604746018590173748456143233404406295216584754037862440126973316795881878693996542459228036680756233466953626223372281227291119256339936898347567153214108748298172606916908907571600727362995475508321960527974136801062279904761425051663934495985989832178338644973703498080829099643384164002245654670180012979851794741906567359827777029355902335971701816569167501770819232945287197841222264073562882767601480492717870679080579355034203332989021096501701094836358318914213268281055832691425373593197052189700281445632755291579453135552148218849548420634213193587282338099748075485981530636843378718154789404025848994507879579028059000345614607236784991571317012571453944392645150861212494887659561446146245516813097647965162424388696671853714080210521675316918565626546953719257129764265228)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [676028851320972059906288524433109179430924645534746490169959033681923049263480234668559215610285568038506557612335220,2046402193017340862119462835507538786906009807408096408952263225751951288187056127402356211419623259046301152397495494825775116427389,253903155390880393487528392232583798910,2308597880447749002584670241931798833799295,66696020751470984332238641286424865389959195665997090630246529,2662075665158498692758591370651693309655035816844445496674023627558173416073070011386243258564240334438807184461819528887418551902339,30505942508893287263437985714708613,30506011848043777960028193713594502,68544527687098608882681549283865648445840654877431464445447339350381452544273261604393562996737793493186761564305,101209383061,7413156490676992773652318816648905511763441139932057504163438450509521368822577925717398386607802649508159644,245256683492843125474923215834355015839,43243523518530599723453031593025696,4035078225666132099679143886588376598371704747745333578543598496167291698451830341743388187098191169152793257941158437026,4991683760158784831759117426852,1041739373099355179333773507664016218214481359213568189,297767842471780715985055144992405725374,2562387610757053458006655055005472431153685210870348759682642818850324018027015389234173663845715339485679902080104505538,366309541181893057318068421,171958839053580244383214956009775229980534632751319232810077226524916971545313772474311333008018122921839445123367552975416434892,4660951425692861481990445865741591323461657840787867581391790676845104232090763732629255107838517926902735053,38182514099434170919621153361474289959581749734666619755470800633292868398544271740892099226997407285301854970062,38182514099434170919670045208845736084372045363481933712261076477477755652645843754460465737148709441450509705423,38182514099434170919670045209209986501664369564279332819790486272473206934968119914695180563974753994926486298832,38182550829008197893452775636976554335492274342844549751797482553997528974550694003269017492587992502509697605841,568963797081648129628402807681960917069806737061448748301744330489483554522405274021741407704505479438546,4660951428153585317339053127822890022294180773734726910228372898815011612779937429872376939812311887700402387,38182514099434170919670045208056452736348182225743415058752071185309266339890052928232163021294126625960132452564,4842280038183766306209544450665150219105307877699310134286715916827449197839497433265045073142261711641092368810249396437,4660951425692861481990445501439299175159139387839000250698103498675556956684396525224751284158419368847450326,4660955911744164781913134681181829491547332834656257017076884573461478086898339148212942738422528407641366743,38182550829008197893452775636976554335492274208039877491965253574050575318961730071824443388983738683212347580632,38182514097194426177492240998956086235506195453488853245497011566736093902606224843710615307615580296218193010905,38182514099434170919670045209149278098782315530813098229131462580024140622030909756138784219242793676070092644570,38944762012252443301271327436415195,591068576128544780360652820672604866869884979449143934863573398184532231584720540954729440601906020136598995860562141,38944762012252443229207136328720614,8825951638126876824807568609772768990359432583286007577493204631741615344166623760845294669752129226973225192,4660951428153585317342534815436578703167502713103845906498304546112646344195998306219278411302489160864080106,16458891953818143569227199245614054489710502130,11330096293705026225103510946061609143865778457,208792329333725925566629359206680180222784899186221805032259685415291639703745921318804933095090270218912439554018749219784963868099984072987,9321347339728345955801354838483676485437773790827616797471589887339295484362007171011986942823356788514070812,56670296388592740983966773274735859568155973109703015695986640769456201901866822223493042162565056086329675325727,38182550829012845868041425262083592059729906521560706936879742408480094609728925486605464564730476078964236460320,171958756179495754952301189825852722719159672821683728597509386387999487416720880600655388314723390180571225414708630822007709991,8238815992433985897543240545267703937103277479839361078540007434751221963100756988585238969438125242473095466,2582562669242356110417308679740017808514599381447186805731306617886139202160536383323729741885690815689649122307100221786,568963797081648126644099094336358718624297609761256164645573113086778831582208205244896547786816539959644,1393930177981573107469214497473479325262175,446097317110909466358948193,136925088326930760595301629074065334627,45284916424801271274224200937838739943262601184635453964743755673765852808119887047593439575914769403569401576634493121438053,9188691116784122632900050044040549651871703399,4660951425692861481990445865645246877462027766998796041974640055265502982818419581446987048369683832114356587,4660951425692861481990444712111477942330000077480345083104530968922633105010225166162809295810275722775339373,11062111615776978608215813993437281684174709110,1372114217902114755345994541365300887298423,9188887150001254459637948289460033064637342074,625545331550394435722700284758981257715100547720764450387001882291144317048665288713875862618796789055999567447826811,2582562669242356110417308446075690061663112397393906011403863806132104914071366898483464165273834865325759541477816508797,21156353388898712164868606392419602252152284249659676468971050142315040447849815318877292655531609393253521713860035584565633,30506011848043778176238367814689154,371650956664013228843771401919731895206951881118716416777845441281534169744731775646576740350428208074203069865892453443711377808,312791155447520761390175330744821175040759551264012363774933396713262807970050735249189423920079955633189533882884497,3451287887350726460087641301129924607727315330475052927724943235916203,5538028350021678345792341551525545252252826546777504999264897898748643823671984651305512966454757255574507480592383320495,95279745238762770847468201942821559751539696241171025467659495713842972600876167543324946260265073999661615325735340969418951122641880195512,46359132374085425247521063313391976586198199901098058927065424123050693018803827914071245206576005430348426419532753031766458,5546274849882225553863759471035,371650791369730738717291379839017284997466024208285225103011871845535323064292266202285268176832233266029617722927510096900628925,319035490661869588472099898061600170466,95279745227659906991556034213754369949022897460621551671321474209505555975414186070925038901394038698587842171759734002557236571600037454322,468102086227073740254800414650628315043028250557807408472837731473766619223014618353350371867721146469190353212063851394335556375385520588873688921937961890518791201279]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 143809891753826993840396670778276252797583132029501077482652756971913921940348852091334584270277178782012989053670147775404597941072178724865677850152176006662580011221209311510856795180907725521655166567597601080545934367254234249133600044754380877694001933366651601273994676274840324252590461312989768114795172520792781277090697003626049675480658205994500816091996232753883379364246250313535003309434144147041605290508851162266126938637037378789651467216366460350242169992029671490922124256049449408469061106707507292445315751033364591641369297699734712646897118693288086050352015613553487684527696760115896661424247066912690220563258825866071624641069651805769567705557826105788409411802583676758181112950453568132207712965545231861433283785900933770793425934101885163760670834701362010378349613811301353275204206863407283133610774042638956822643789060248532078167775704168518267059616792867758407868437488907326358571758955836671973952313843095239325931174275435172136530924450346738448436876022668619468796518817397151456147814589233014855872535062926804244655828187797424251406441973354928191851481503824613078776083441526249574577972050861297148337410149663059357389408292239069883934129346604195022419873404742559909346749969273691392154677068209554564815601860538624729119444484129599841569159935016883749052994439488833228083040590976187813289847707824406433495931473707331816086157533479012343695911429269041959234507479427308742211175499070533358502732210689561320755486220584145822694494955640264347284295553743583171764877016480415814483480637191074480357215490374523023592978173046186160719041212184035371544759114156318433409827612955129694128657246130570075896112966967018888898363610520287617191421777155384211770102212770517262038665001818300336728464418643144112719432456594577675852892102687303028371455411342622570317899760756252666935781170708446953005714133698182374832670163875724773867846571261755869343416273201041960722330019587444730974174622279591247658851589737271066678027046985747703876754113803104467189784650963293402029726428795371377601268102793820530076548631443495557392247898765521555829452392480091723101994129446010208888365202533596151674213446245547523913855535214318448120313023267510984763323972212294735156703998862438779174851609103712621105763109538181386110701228747626440147210317715019558473708414475253926572082687995064362058239918783071684830658807832593958706353439254342233482486957290292739380014795732158043615165679015995770490066007726157749210142801686094681318626327118463266421765549711078355491579268623564810734785027075965204015155667772798806507263472608241844756018149708492973870166831782685328001649239270690500586810467373680439073956421505903920690173701959050841578628214656476166621780581993844482204531263759632390312401709846398642557903143555327993984567090687490874438182536224940039592258639061281975235430005897302335694862897415132705875761015677460797423953705062902957825039683577833307057019078740764769146552937467518831546198611753092330182709722409097658722898994466030697093412646736422516206522598321)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [312791456391235157143131702100643953492672280009521379116128101894052035635763720314719051343058662303353501800047230,455768723667826499756597888,171958756179495754952301189825852722719159672821683728597509386392937809016616862454020541337109748827145172680751839712538370692,29938936276056856999527197572899472,204715716399240939482502881900325642992,4660951425692861331232375300034116809144264518220481922445504247692831842808037347442066517379809571168690945,1341043953050303692792970133874715113786862054304719633,173312846941662259253564178313816901116334902465206209725941410041721268287570393267081444603771012693647446255045401139522675556,30506011848044368562120718799250328,30831451429092023647883590702605209,1269208222119133182712652646462102258625907199952823194,89998927832279151373718771348941664244800561526217110967296923,38182514099434170919670045209209986501664369699084005079622715252420160590557083846139754667579007814223836324764,28568593872963437850546376529684531308154816905756328708908163939865439099603294025767170856497578723026635405372579683465783118949003406102343695240117930865414163730190672802,1408686131861999970442133991253628046825854630401639855940809516190206557464818954604917000259328131026187876177507190011950495015843,30506011848043777960028201499141029,24989711411647997950219589423768488,95651886665602122319208209002735127579072889126677375479933704732009852627775148096338067876606674697274257920148055380396242694789094548396,45945952216069056532813787884625941366305677035337326002981226644247036707781469816233660399071719692810592749887576160183213,1408686131861959620325013152570669482506934472439998612745746665499807611711301313359042607542617396404294773813883250059473236108206,312791155447520761389274072678187333406604564682498573204449591436334851663392900232046516189084439860123091333129135,2357306247030429951114795393970,30506011845625926320794536512365491,129132438452,40288013329350044787637,30506011848044368562083334866084790,308697109349903941006222820713840678502604765327405230221980853982931705171669399845863644097960049524120611662171939116928836536,39667958075264490328286551978174643865617956416928390979824630073400528196731626982686493751266082570954463641631617133421500,2662075681684918090037871168607340740393249479866333214422592219907093918384841643780785037654409971837700855590415056162148935902144,13069553010992042246355860416995210182237063697913593570244,30506011845625926320794537317671877,20352904059119139022521958232354248501196427005626415098986052800356493745958321072375339028112798299827889294012998883602265639827383247,21156353386435635949162486549242328625925764252004985284713268127270783092506199170755267447249602473156883941734993759413201,689573591619530979758448897950158568107209694975857932275017984138745320526604611530128159716765508339704838670623699,38944762012252443229196140943811541,142169565009417421793361984039152025707818167327845371736198325941090782024396764555042120782186608313319532008477736144026603871850683540457,2211829590928755347088799164256567748294829032053863369642073402656911893204799189476916469587100766618910015374689308382551547218886286207995089144768795714394426608162945977764914175]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 216447449838683588824301176505383634887171041937686217925229480984112412787335182302900689338422998481691401841506331229243512954790061583896284015094629475429127498493488812816144797245568826368502207822907492482233340290794232417012917059457712823344544364347909850970972534100602297492568385114577188327628628534310353006568086778856241137427842802672141402668704011386213034367586057332619209280001831440956625788483320789077541467219084618390935034563632424227175362509323063678661179343806593886342988990464078932968164729011757804665041548721757185542732804337499742813887220016188596855465509296695489090086081854634003436347610435477791662682177569981204081841228230272945000625825190902016211366075188714914226406128864456218524177125321285690879219510439444567157140399372439746688359814444036972412743832473743198227038550148951791909152954692403092101895977420733234925623732245578136103832018027160476623703595620449534867586721109470623486604134472417405662669537469359822785383466865690976481053802783381953568851169804913930766338541821229096810281128819860444733235935590967112217845702223127405847911309380711954274441703496975838110108809220088992063984882170491225611996878155547603826476856599579811226994377406213785757434629687623513288431363741961705523229159453034810285166492391284623087032250482701244924818373075922459052212918579692671174795204439338665626818221079496460568418079818734773243592727492249205766193922928387441553322527491335335331678689954959003727877018278124627096109040907296721227973312747319474653604315612014850485171418802012304862888773373342374418227896855585422070657423758788464765155743450875672126360669683557638800822485908080637249040088614357337427609989516896227647724346891541903879697417964726852250383621364703417311130082036815320574715478447711701018464429224632439632364877339753092258182168897944686268891404907546640187289663419027434256399659351362788884850064667231022013259470978264060075692287396977924807922213427751217152765930263011785057489355978470041723013767825180953479064200168675929525036429984648043472559908348742238562725052510244583146086687396311973925436802756283152077856276575567594638002055663571864996020251833433029403319416881958785900815696037307693858217141906939559761179640367763007300978715472319456885015634775371281406905419842894545290404879118539727479701635994931717253699720241714949463781349194689505590153124345418016721447668672892102518562748276527786869197490447315512322495957689674834870557988921837717312440355124720099877827103822192183333604947807945333683870737108327831841778408692367525598286336683195541542953293926561596696731451741569172040225985693558201322545606177357939761844473651910703696839848104467061347061000573218237254438223914149120908752384616723501126987351625640721220775841131397150524878351302190585401129519391501777015601620024177853354090165)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [6917760789623137327144381503263654732440914686243043908201494234552759021223977322203740498359992198038136026,552897581957250511639241162814203049524068709613672568517245974410560022071219285013109632304444030589244405249582369,42090544034732784305110724669764953647382038162531080213581955296546889149672497235057203095807975203375885165858,72302195819536742047304712269817707925921441514177003806786388691812876404104141444675799129286139652324748010787,162266383188318221134120464160026333705593808596327694035688932053386827746098981347277290026369886004445056569487086759466413564778759955751,1292693544441201888196482166877309937186273336478120686370660702590347250167232303105392830377784407694296086830817968699230344212145597487097138,20991059110099217219658959895740033743497106011658984615664259717905770321843964984899388494377149010536502234646420553573684,2308629783948037376709519607059730924840284,30506011848043777653779020200584544,1365860270508485363999800444077412378853594592356432508140037115558441323544800803984944003384792672646938110132788743686800203505805670603662755,2562385144524213000418509357244253197288519561671245126108224416694229123395702637851501969781447565075569210574904599973,20991079307321330952694496046095720736287779506658037955408965285505698991776266086815943394584645844737708449192723246851496,11630828274860745858184082078499172776135328828040883918994352184748586937990064268506175574621109142178726832986490175695430796284372400,1419778842146087140891611618559703175360167469322569743956593690869214949546733520707140644571681140622035912876147378031001358935496,3016220640196466693281465321116433205004796397453356148169,20991059110099217219674636742170614504792842297655176229343415848041071274516233844754629356081337355842650468353478693594574,254545552848790714708130326576921085923310017011297011751180111756732970083331377282687660345243469900287830734755071618581636595,95279745227659230070243993000091030345842041695262191205432146892365733498406546018488600270714185086956426623706369684476712000112029705721,31072737647331994195167918283729021362153660854521449881102983868729892074693754070644167661206864475383773353525176202012155,171958756179495754952558101991717564061399263770450468741621489007677559561232818314678600223848140314354662224888948179062597117,11539956788151397411197561507644542311408481743956848963462891071556270662689340502195669467553485468255374892415751437302059468012496383]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 838725747896272345800519283725200997820411340331751802171510427031624235424491628257675901609997151339865086284693137124770382759088046740011403532700161108956404734550151886499057169401456715099073539234843958467093827828894800911475901221319630839849863959258523401787360041001241472736626591583504332651699072063123282539663930019102502511976833553061298771515775391833121650738149912121968440219582394203232744884361101090930452883118315958402905788459902449467745569997352509235192832348669347067245681868324177507871612631071627883866007834405339993494032379477556561249034465623424477685138650693527597923945612187961976988407411224488288787237411902894837050830352000719062760493892903232337348293991844555227685395130780634291772207258597987876389568100235992486402787296463112387428591788250157531781465086144027277516029924809021479130565092572077262130538144468527634480449139267102222131906885233159169878425818030569338104433995416939021837546995300608241244859295743644891041999763269069420858387028300365964435089085812509991399399907215315718093840695202635671922033248676907133089801056004641062570061009262636644053180840884552180277786584834060390807414920067172281663321422004348623178911419486713073013063239768398971483676998404649901818206463467864487628444354126473589127102000535544412121494638520522799013910076104108693603687573407972740914395476954847317331143466467061504509167185473296492132585981195220893345735795580270258215787528630940943545392921471893908990934579877608066982623451478763059419273801610914272230415566079312798603857292894855079110435676326184489656934759001189614060938795289426757172172844014577890710875365546715881577269657937646378467063249884423082011498651228146550212191766006800903454701815686786512448689278545648242896474296004413536134166703948260390894902043938104658573438606133558605178904252810713092366005956554267908466140843684243215582816534769365966509891729238167974579649455406747631728461760452290896881513153213847479747707951313172182935847490332093882515187113291783334580515480781459351135760978836399537315087722808047902585851837124974121676363705257137471313211008032655151939078495220027758618226625501589341563798581461947858365542385679565182169214401694249471246055849757042188711581261077384164162135469914776192099028543249625044361142975382856004157402943114853868862809928766179275352539557332041606971356025574189636421593102306160887357604190422160190650778517099711624309528383132613497682129425251746903666626335433049750675251149056910163278265930061012589203437814994388997125553378883883703273979238574906095672835526908401567867379729801104960819165976738623152685299741916689046691955886993469676744027911676177492166154180433411517916259925862542780592832104795864066726132072015726422394503112961055134532251491447031139450679923998958488934365874612625395074211556)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [568963797081648130125786796958791880388074261044116066704189672156225762928884961204417504514593299473984,690804603644631188882217803169679537341856577447864270541616825541849203967523163658868237461741428405931949596714570,21156353386433230949813298733853389240337942577361809553596614883560894131864350128987632209326340850208915224888338888631890,38182514079275920025455618457879484900509925415126922508268815371486778538662081406427884504459148341862048310875,37682752606189445923611180067440644197851168902985440543966813131728404658993925376805539304234930782778849251577645964043937,371650791369736895581611603646923158434037511965146762244771871209811535161519011896294165028246879769840482259152306371941213892,45284916424801271274224200937838723646477042291281101945727869830729783608044821977105312739611468092471090699992090074523336,281815159430835933474880638420690151119,157799595808159569401429790888569124179556434676438462289034820782830508889110849050494649173541556341486808996568394950399754103389170018002,18824324472458768444223765541562067,198774839040538521262847820946224116212067358320398,568963797081648126644099094332739774069945390723885895950342400062695926343158429868842822922811711006599,5659071313056818699323128243566010293995324340904568885978855498899136616687434827107480051799045856413953117235708012427,2582562669242337762428381193097337553752190256025611477326517437396030002168872765380645120272827489932732024466914256790,2582562669543299874089360976753337053037291770485709985856692318168885825893946817835565087701107932907647414063796955032,2351395859370680933709958784431777385469891905630847780930846099281466861059984006221423865638104433631794368751847082243286764726174,312791155337428343410952153750669985709413243621059138388746408688132805436634810173662636881236960302945866862405546,42090544034732784305110724669764953647381375540955312564997084743943027518520713246723716640700901302671847303083,134470283181828375653503998912675338342739418326956,28272680760550260237964662098270874479873355747790918849303872844840839096,20991059129800971888203302176951524165384220544554553702115045886277463652361618848862265266564925739788855752650724764395499,413071463209373463175251540695404183859647853292214918422550652917,1548837744388272044731348739934819940124674494456649745600147592382053387129101818632484779912934403795552014631965720846405082095546789252933631]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 400040386028025952961913943468427265881525061783718271214313736162201297476802658037188259127242334695341586192401670584308725726797882745968204935571336800095523501082372305259840664329026804459738120371691883943017341977138086851929410302575895315012294845964541977151440978857314948416909534035991614758989013720182443023622284756840343118921014197639176085323133387642954513692630574559742476613778702590110043069314495033117375537064744085114822994595331473911174617152657666006628027313601312974051874896192871518997076119577812641583771770361777035917253128006625544397470951520851319333743913636131278058684426192764249996206468117633624025898135577468831304894323159706559589015732378070248901255428297813703361524095764095926369199680768410232976924505991648001222508589624912885838189962322723496597471946719864752721925075883354896361177379115381305801592281565477401997754524606155834262504562816555476729808639074327640588618339121047391214324588236636411974572246815548981371191746965124720407128887245969036658580320057550618320823860218871910546911527497425140465170589254985848655995339610279255796234186498219820829254275025065579077981172699172051525703108984161632720270680528609939926853980654356946236136500737852312269998813864950173469669777291767929101147165480593711443846874393501033673011266536313097298004095752486865990802042206000613881428704414103331931180417889903768891187298757694869722185634572894528248528319728654520536917842630191326751236482585895972637894103573564403743330106722883499480771189951237405797959938050739148338536003885584095976828025101569137199795282731402094361336971258651559550939285362138299496050789952087854469798843499120545937492715576123196926247695036603519898528303955151460474084832494785241303526800917717457721785380234135583824312883855297941465082604872073028899629658172658214527970053906548685300118795744096334406926402396299793800636538070707370186609423369397028330660729760327253829749000951038245437627358504513772315888574909967011092080132323916190116771055506172791467152891911861354786437715059768274066204170280188443782196736639460947143051042418426579889272945522861496339837030797002453339729210685070400804716743805443509986801538093711371772509904470636772656508800519689060896580708114887366527628958867248704458522516480746448505658524549210308718817858170520164360960013142849264289234965475805013735648239219026018379115856737474073908349625330496322853227035057714835055292374617582236698125283822199459363242500244181565792334110797971508211237955579523038505705070915935662978976025302064048999471495974891074773095905500654338269887761293445010618953952859639949352166492800831352824268016388062754628238104933258039415227238815383016093699515408334647109878517174013741941702675886281227298561862112076548375659328788677164938066884)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [10986197228343682806160234690998214413739594054677478778977,689573290951002820385802871797722694409008629818978265626913110229415881462646624301035955691704820084965864317757560,16414829489969284058152785928357830932761716981,173312846941661027940870549948601796140433047052066419581894036511075389725271607906999913003588461810304975966190533382290647311,38182514079275920359244335530191304993909828933839115257670158213762157983507165508735183225783484669562655451423,39665940690084459236939731544136500905053128647954197288661313179044406545367455452630924256490380673120543366119734881921313,142244596290228108517109169756889852199,30507170561130360645540441188247848,252571250107121857723318209270058232105,171958921685602201032240346685683037734512339295840031991670910612315786554285169348964328238863276376705403072362912488959879499,7798464258163324787605920848677434040882571468138617634058764831696273895678982566829926357958792919396755810,2582562669242246017999330391195887727431122222120253950510721066414095733377822500423583455446606102066886817340320754073,591068576128544780360652796224194139828087780944995924880598021469898223401565758467121811797741912848674164106701210,39665940690084459236939731544069751315154500468170395513062987900915319606262060492646431701982768849900459512741385564432804,39665940690084158183132917538951117679555221553520738481204264864883980329859713555400911770964643668789455075482244565019114,24578901846803799152248796765006810666406112542963911140406766896439989864897189036960515116411321746699615852788076345721162877435488767]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 13679484534092282897732121829226774818458658220332233902915753929654924888438367878385982036242338555691106268592883626330309562565753128647182163121565849620325232128166450626288713173691585028024796064608257941252804777100996351221814994489852403857034812939293126086126946382234780525853805019225378401325574124937787934330173877341086071454125630147325110137179377253147603379121126379094275748294502738677639441708510639347197430212958396043099022659886540253017087566829584489055977464203601544784691449381279138270799830391991923407043044512741658314559964400749155152182072907191915270699028925895535051148978760381749819233129547947120255148312653792752886065923569947649789701283019624659935556477748557513876930342624160868510340529599889477481129977941004848862091171998981146433609715999271563471676203582794040610728809309892805163143679103909315115588613419383080676758900932443479102009390636509067446034064868274199587584898059117761074995859132710024975128233364445283229386561275783799355650450669637317886229730928184716169577732666833416465944371445944281037392020017192587172928165658569547737529475409836115306125305696062969740066701820210092900213234077483502148660963769210559745524801405367314834952344427941775538949210892717141011486925414946337380142477596724927390005386740293196989929768862315908141321313801488550508913328022743326594193380181706700311511176912950561041821466730270330096029886519573899427473101103292649604033921761360324990785250207475929269937620296070504038177279019302934718840845725795288618212087792024701882500373593210714583804411059396811860730684735420948120885758722940881000118741555986274151217309298213790325504504365501257422321104207155101867494062971337436737617433145993282125552576675931439368412985901851201618523753979807851885820510834102046040081085850231719923228028416692542169289846668530584558800288097739332669321812562022190907236877208442722041658677619121813260325550274492768811891317977445077065279383679507538749038730863503490082954035955375837685639365167139975638813953530952311362762096612477859342285399555739408668900966529358536001752308198973421583144524842896217633204197977464959670599731451465485216677044111021776100994908702427899239288697183014240993488157566746381689676121201842822784415708031457457860675657069097413940051181870702211346553459149316081140949052673293069470233968929168986365822178253437005097293744898185403460003224796874908672184142614171169658078152971632147576441531284011232861333051645736405932559996747445971823510845379104970886902883700866129048838915087645003505747783108537378995141785930522120481982980634991773937220619875497224545369418179282955005085229504199318312873647229246371321875078518384100452066541914324305691920055654710699950537574290463068079370251756793696958637472395855374978630344672093)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [72151925796941501508868749538661106487775493270106927123878689691087388014717850259157329440868255814599791716870,3723877190198438969452727544409,281812644075325389539402783025867795035,29856964834787577560138378168937059,38944762012252443265240331392658085,38944454997077333360948881503824552,39667958072801413672213015550012491157341231005417495421584458167037852929374711549878825352193571723159016486911027399731884,134470283181828375572433781619954354900143692098274,4842280038183766306209544450669227276090220671025281150259167305689863191751332750710409885916236036780812253924023184154,67492380610015931596587056007593145693856043654012764711577856782114912320669423352462143580594133348515345181498,17363782899462600060539655248456508,16714488300617575247801397398776638,17201523622633386697143679191657280,297762730928215942750962290320453151556,4660951425692861371978068302025300357303808729753643667673885675891624300091544860332723018711951016317791056,325620142150928148274979902284582074435908689830180560661879115878648837898785985243335783782457919585749445590352434628233636742,737271216801866181585625932420047202058880286768455153193975229319,2308609180265115122007133379377779398945673,81320599337386894543858096463639543171559039339434641033680437096761357763702903798016718866304252552519333555082,689573591619530979758448897950158325273598166759724067342279631198881990225749730012688003240214290976669188019563403,173312846961858250806173975150505942085720262203462156899916091215599472177852437136277232502599303994110010357550276012564130705,20122190605559227364356644617628569,2341280274930123644332304671070783234550682,1341090721103003187315510008689380376747908491606666141,42090544034732784305110724669764953647381375540955310957715719574142859325161028490607364342331037244917612129184,30505982130228099601588704823258017,2484484004688480046969722518453133160329140131798770022986362611339885319032000788431031723300529491379380591987264031276507225762757,1101580559825538052689377539030666222915945108418603975,1365860270508474260459519032027508245170910444531344977923952282874712965531449215648515030515911845709133073725067877390947790882151687333719005,1365859526089232956119488271235575324121871522527857161552801988049454152091196791988925472832578356007159349372656952187749379581921942971722723,94535325986354890039432766497134118739475601603303515478512138420607029822790918017910788139912923552825529667902465005606815156015814781951]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 347081625255777946469170853956235904215431503973111041110170848033004360148896139390717915988726570817945291142792535841447445107391704565261360406240143665225806774229482507451566955135404006164252403599734958949859896135960835766669259117891425836936003408381212095449724150808315444127626849143779940442642840101780737720013037148054186100883881161355868277691852635826161627605024789439386496020304950263236181711738545912690938864035946280571605899469955211101122617381763148282036196549416437631596476050348183324829978787588300302374035960264412110262826961952655308312840225850487493702253718565550381610407931498682319596294375193000176615031105453261898860656148822701598517210455660824402341832904832271954240519494473125933397338516376229517481993316279510666175900094561089002845289356633925870348447300761317415712836696392564632905799622622181397675585733673923685184008948041853816051534179966964373231559750797450042257734126644474309463232147605690137283210641890219092917042431829146911381713178350812668408635000788404507448128578911970712224226833373644668348734023733081807620570843805192525105090389826683169607284463839951587949728568336762929164480083038591608802423525535752864365271455060715718289585462548331130997387761114676309618149499708781159395553450891095376705903718090375756181867970030440161960777356903358883732752651240881878175145314236559358810099361832157442040652461321984453631014735341220154630860405201798472911249405069921653380697982077109997669287300948234045055246322332495332444996255760572891028075352753350758638776479498718616454179509765444124830172772271311128616929746355106960839677736646236882695785222472603133499109181123122278251597321217150233316727298594288964061844452960608871681686470528662302624614490998591547090080996770225424381782319912463679425610492066909861861519330742677322403929543846562721001740985698345533619281515887981234947149703348092313999455778917350680897776412289727545614933987664113204336897298038012133242398766464854451106574396323487306751261613938760068378985716036381807185852372764067279189632562340317760349647103389279234216958362791256577432324914748659975312662086804974515666407515407585914421054911122385315529572525468989859083492988171475096695297367888268670500379526281752046063348792582483768850928792491903569749098768938948985451523108092696400817011994910836026596695263091576975626804993219750514795760144881990970606746302527175836917520560101046401445654814612859998917920718949482155320600388888379188068163908703144031165488369958668956231099247352578809834763045479577881007363900562250939838909399310047453686851657015946608656196442286139945293255239762696471841764435972714758896993121877526631203113964964043180264573601801942628193356726284297671963060548089236521499754521389330724854711965572795061119155535670941611820867282788129934930137844125)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [18824324433768419273541641257102369,2308629783948037367038113050142697527192863,568963797081648124156390086921372429853163083760781329000038591443882815545512155739150844074952986045737,5239115798283600255754321833383,551666269263601984892265805737540784576110259615450092466533777817656059345313816287389404473380208463657992164847024,281815159173334733749390673818695249330,4519250077807519204670319904505856578409358637612930643309812006950930155724399091637577105931902418921356491232420933075,62722407045186644225524,163699602625859205878435143406892362289510159232502,4519250077807519204670320538667753062865356758440147974625409277049732959834846657876273035530873515210202025571270110716,303281904147850558497338864689383433171218476137103976882722178606845974002515838694553639736028980450425124407815056583737585151]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 42599222993299455922704263034746591096822144658721227219874451629545604789057655351172765551833025789212204143254505249760268437386475587779495527465495766969798909310058470221896900500826515308982519930979920758984748769161124123468284138619245443419043848111750073934195797248786248093025610347476035521766354070878445465010162013125625467366499011202538331704110071440790817407876673687918262683898788156663491109030064869245635515605791582185956036654717250338219680089613914909280543587480515872792335024153209327026041857520601004928508831124829739064894428029614949247052915926393722173751377048984617628377475109515298529349826361187437689324496333888411863545640579447003763776829333804364124817214355323346866108411337779045894314914559843849925091340206419916427625676857398965279628701684324144032490638499355356537658432596535604540370178767929863194349303876951794090670847142983690696464498873036245209265221171948755216441909389209574051145535869472125238655197748018232792202646502093355370001366274506888227706374391410100560271045857258783422622744808916874851769587474644343871843925102624540372942260420591220514714963151375805430114940902354737719876739778100406858739631073694713543458683484189507332420289000760289308293983466601337960778275599128707265782005025159282419899227304901858958408802397907048669909377554781051749392786317878740641476014516640701978346902622023059730587198330338157515776905792402032215032331858092795151382780091053644587877441764482421141267979535582092403576076855267574506540626957774887085956121410467317622951898438374876956006253694859155251911075149029629942485330745044643282020652879395188951217712252979921783653733942218644030029861417625390111576449266244885465789177028985208271446371592099813765302893575696922334566786396489551500213171551742192446309395616071414270108168199652293062707605659135622287931993056082656369765584472757603137290122876093634357625690043261213520031867690725652500688604783142867627287982038132189649892163920222577416759055531049280745900319193050600397169758654742588758424413757563347019017654158773739175284807580655222293340255971442350032565864723044493450880172903046068366662998549514541437706568593098986424373145645404159529807840372940271355835131180800427972905484266543590210254347860491185550415503531352723902438904287315421248083405087907448061636636305924733123516338029261262618080757335213130476463698883310918689183977959354375692636913245508077405494561688762926649746507193088772197606360703440934086729301779466111101228640413945055844870324152615714122409412079057844367186779922672747462940018911345470826274908016229078569110867422456437395262517284558047546984922556682309074937142867191793809908068159605228275649291361674474436849524260072937847978399887261022617345850860623495311356627850565454782120298923004531910812071489441176)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [163699602413516362130733698428326849672098945969723,3733876215947691549910045863531,44708187053592298687563474558115040920938132014268552207170693933603399251535687387619455832251750613013397946748554033868442,44708187053592298687563474558115040920938132006857858495982457426494856210979661285010176813650754514488112570242113736912540,4660951425692861371978068302025305785389383414775282624227314235078388425721089539638106706372948852119547561,30505982130228099601588705628565164,244591987909763624186083913830461124269,312791155337428345051657236463112044695810484828531201173086368765537420650384743403548455022315141477590784482062016,297767274564311812705121484557294513857,37970849813664483375029323817430723,4753999269073784573876480519912,1341088526397160310835069669588679547165597692532633372,4842031312719038115464466286030211162012745283408729267463604649723882705149944084025026770782937751429435373078035148619,591068275460045739036753554483596448753913996957688131719144648788155274553612704152494739775596477842579315025358680,16714428879495689549535008101281626,568963797081648116696541540774572797522437589081255330526597372545364294444768657289994609670932375121790,10055266896845168839516816917822204929122975021706354960523460574775405678637226026938971754291989523336376191,297762730938118252958780045181438668673,4599945386497753446085996033570826253496595141637370201921018856551214112425519355153487040444010154211889844980272967555,140913745711578420824692271570599325573,30506001937269171051664865461284743,167499441442216961070835467190312415113,2040322258395047904793531559819,29938094473203659080596152629407629,350926495292236060458169623517155635087,29856945022911246148011396324306832,305886569966500165568835473,4620119213670197327029079248486354115719931931699858815871361578792947316411878768625337738247321130006431933311211384725,84176427118039875749040975035038414263996140344579904772083640073721517419221174817628077908435311870242103340952,30506011848043778176200983613026201,36030112684213072855882047463700257576382795868171326256201488649468770104787829690430114500714132870581665529862666594660250,568963797081648124157118661866514238957432076814516668187673704505336281512174096638542199411860272426908,46276480200464180905686180739808946418771607478755630532389319584844847203848807431710620684537275401431189668294978569351069,4660951425692861331235856805626349272008428814821639984124216434120507244216414530832019116369390288488214430,4660951431434461404498649617350303069096406670509497065599826364390672874284190061131170318987932917752246175,16714607142861346644334175993769889,312791155337428345871876217511546080518089014849327004759640296760217547381736157418411250135890538605647872991014820,591085560788503400722556905166603622840155339415583782424388147389501175279748870550888894294157359042546378561662887,3308045405387804292319843397544,2562385145275783352005595160935108526778928749162060983798817803793472586664654321485497209485065407190172551738025947053,16714607144068501486533702535622575,2562385145275783352008876604438658231829591786989382558607443347549356391521580084115322950237017839671677509619220066227,84326733843337401075519963487379050914282959729839033323822929568436340686503194812393439139450792374868709060532,324943220838886933709818299790272997729079234430864390921890266521620806199514975435181034675061301334808793885721626552423264191,281815158995067740428888890052562923456,15578613941691196005921510479278018,20446709237798127387787334641037253,297767842154860811782640174700135722950,167498306142263419484267940755495366600,134831242885678234715287371766528832235170915528649,39665920515025673045614651628894405685470554447430405216316848401276741241844834876787633261575478448090978470102933644095471,1121698301295693866602653254954648466927601,126996812480005073235230263691936849515009609949839920271961345064475008498743458232462255199026036487348426211975226344632680988835578100213251624505832520333388144426083070492495991502123007]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 109201289805453954996112257925748688148231178457243515298191301320675138467092252481193592603714126743380998563359262005928105146138773184356988513617350673847939290530891099903328009468001319983378339206568673869470751348341336142886461277295146300424325617226169012300480743293725085650842223789186114041405607022953671141708694435511886802922688488763120208905335398066881131172194918409809878117806222923331945001907872430719078669025266925866845552488570538300829879747582057807381269122149931895089324073502938983561998181606391670870745311471093456830770884318952020736618764501203274412782162717991061686627288281473037485393383644954775961034358462772359821403209657977554659824617196868345210109395214601380254900463628736222054323062391081811446838648902449751443296806567294170605426770289044352813747872141994036195813691580780651423250947834689977052711346400602522611211852257226196508300889030012467838410772612869013317229535284619184064603488299205270813487584842991267242262850368909902570154080564220199317117596833327849181427531900060785485546280354101740216967397931280105956131854320042519783037824573918067381939291917822906081537259233134692477513106763290596817943615529164063116846407431206332948497969206572897873957835262340953196299472745911537931504963399805797650057665565489962550483303482991977535122881229725202747738561370019483742213132103064903674846616887432039552200093926708136390305917987277405128734432863837249073068341878195219993412980638641404491854771135944425944482712110523164240757005571768001065947110032013020270010562295017836781909719917879032188028811948520037063842092388134163749970876232909282285653690630759986898310163761290454448029873607697573596252259084001859416928836855853110329426614561915493441908654988727242935402206493129165137501265464836594753112587522904722917664853136038144614194371781182371383210765057529841596577451919491629129907297984473299066292001149453600623632966539251894444713921007578552518408709033960790496259918595766504230614065285289198344300428994946867606662895751425489578878972411175299551709921029215786496021375517787318203587922212353714281153590388231634376552491297635185430533222884227643511346342206302795768631537552490545291848575452807681414047153947654507392308005923228346825841143195744907270343882952319456875172313696691308332926171473944101952894533662717092495886308217306796934541897323169066422153700102537723389629181912161674166113452813521967974324532005943861980858210836739918879132862978125407573045992448135880557401043462334223426961287936334303707115269898190978852132541517547364504331956446978169763759134672733967503353061636043161616014771183234548341706703436440370565756038909216512311111929007492757873362045222198516541730649914023728304802706614783924117892215694751335529292194349945940131181135812868495997493554720524606211420204701621001586861286019647498514704713732646479910351092089108532243080933950527599501345995931801409595777484159024638689591783699566545012392108424699688)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1419778842311542788141702160606447240093789438352524961280858912965504885566772183140475551583475468771322377157657808085049826979924,591068275460009903120878660715427732817784574956315858882570378250431836201414197575164064956030600945623200461598823,86751195267586295152943062622326549285687162928775014162581853819031288165624340154596465522075411962437087180733139340266117992627705886600119216877825,591068576128544780360652747323393857301224397619805868506502799445006524273272909524849706600199695265539093954671045,316485544778883636365566942583701130016215436155438539863590084454743499276554553696404210375168961829625801881006550,62992427509415101720676402060032623015830053574934472474228186000367669174115448726667645775662653657334082262491100072054086601210805538159397225535621913565573599,2482854357758896994684024340313947104096755,1390293589210168247714987141825239643014786921274273592795174514084813714044752653531072072241471126591112471125284543678207724760316908365001206,51293603991571630543817437713891019406625626191461810128122804105590625510132824123512419942208576967998373047788163770833149171677358386886452060658566852834865663]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 980061227413094654140267429236817999006740211107779703818314286230439155469514354004173718427940516922128908054405556624725052590416075595631871807425222031039117024740962633625033581077954798899203936602227226658903299613336888742798680616949722027823712044001391716421947589937796978677748600963297025031054611630940200326226108331705796747035419168619038943781667037106364692334628111422181794652818116114551802176261195502849839622634191301090750010233317252660034449839543494846122715125954519080012587147340755633940574472126896936080200066974255869715583601656825992846745757979925992341855755301367641423174777239589057188805636954140527015956508307319755264341239676728149407095342670378071559856979649993584837309333399391403338048957153926915644985685565858839321800448529262426792462679005548354160748607433853714000625518100479176409835788027084853515853682500747048233281252673824810368995381657885978215291114953991156987031119760490169135374901597216398843543831070340970262635900461541564072750787333520474752349414008799365720862270261498487495913065607297136643192752137951606163588580125246576292775821491180523777311538270736059552670130731256527893638444669918052119893883061553588664259579142190214178056971884489082834503509430388942016402910585205567993924716826986280382538594639738247311639594415935568305639942412749947981654565446803570128766023428042453557034867654523507672950712302297197511689611208163106084869915325611015558189010620662495317669362967042741498306715600425847554692821351554604596107457908581544397417277662751492798957124112413260369119730744065003386842777659477475828008472808037978658377814160112506143559924916323681393327713523776234384196924353543211103018664328729239238356541155663415719763803886239346130387868899054726265628137572512935466880235286717662993358694176729606393432462941185076933128590586856646486564208810808405766734183561675474128300222920432277454571385527591336668517270476951578198546768984143149022123445152733292369222886285955120764087805728727013953439973380204168810354228898237415247683237936497382036357344340338375925030097012351237928512473507834107266295206571423932474016539993172169953820917463706904387785633260552713549250867643615633316527955467665108301642623142502698124140311262972918113322254270194770344450295545095221933717950172298018968489946399425368475982105361259989334690556791417609269222480057730828960513712203640736943117822008602245124595287383775635454224702506895199714173639688249327859714683664113677497378432814674974518962930995452993269992803778761477653108845884502321114788723044004520962031600862350878122645122119018789668054066350802881209324359639569725268968150715066192013441560931599068463769681724411729060742307097)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [34401432907372293261343948778254966,304683694895105715256177271,315254232121984841896125688008840100097266422499608213776787435043548609344988446811934897680025660274744534059037308,171958756179495753298908865806625215618781790263303590362177836957344039417651722302426025413030936417044951818741951419671229059,1677039124678553100832366028779183661691545,69453588510943374105850516608015942062206781028702413868059951146690229195498073843227242893689336747,115709621164,38182514079275921026838075908240387129859359734955029582402521490258086781239703829739501751856185644275726398396,146525977127231042538583808618966706179886974874561,2562387610756998407317902369257169589522907585479897663829059516310640163563903458850470136631371827696401227107188978635,21853117995856476731707457782807521877799979061226208930551386346218920453578256953803206068810814384012661978456198256909722774535254991,208418461664916373102901652183166727305847229124885926627427050528511851118029072241674555163385818271571116385337132798784592474373768721364,171958756330810543266843707004223351821328932279934441425312783524967299737435203174011472715730627584527902497707391680346436565,591068576128544782001157638297178336587549802822346678063062191874882884125519729641826955401027655710503443798012922,401768301688540630828349917914653211628853052544781700344666765041571101045172403374530297932550932702882324887172161527116980625709711964922901753350781751651389780991]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 226356794536739288043329887786694044755076127560000111553042855143110334000695269000906911031726630816162608852916265819477155330588337235380022445659733325397331478601377220145321690578318370032162669386828682765276185440873817087419621728287100648036031014213922193850050821032333890210034415236960610124760710103451221002532875595387813051772849333406039736008894426116968717763605102696076363658386443215220678879551169141360106694884663707551828744782351970254327469332102008523571382552887497932574143958136343891797769489492306616184586057097514577983051796529068000224127916396742585990693824129655920299935670531590661763579324284353994380789867863628009315315416376958897500390069941942607621405110144222116424817714615205827787775866261709660974676655046981014838895025442951733412125708828800483090796275380874172801262110935118415708880489139836849507371488830924708109469715395756911804413344975419722369398620945855432355559666125612023289199022946755283360044009107019193254274713027200993392680976502539443049758826075007331201406778625388469439620344647136947263610479236695142908430063092012790376746980537843558925315761246165333477197200763296154204104052553607293076690680649470748659401981266327175395626080287237091163670208335817679006485915993927367331746381297833449506675334687225259117512418330765245605673288140070896089726587851140563251818321246662300300178488050215537244056389459237752015953048032272203795200418928365226425394619528951154056165433982823707894371393440851414568954550791623426393627679845797275196420097627994601151629617101408300498565009871207505941360207885199172349382356025975966205834123405416563553752335639169363835267094057192145292733848545882730858538343769234356724793189526240946322108421475466177508890247382295516748705937153508624754800312022820830559820202576197840302535500873235994993675205695229044341984109365155705458273853464047652187550483898130753302481312019147474542198038549294091539221539209790489109734743097557231949689010087871375788738256881397533110935202406719764299970438741188907566829363383718723155045847648553415482842508309523237595607887325321229479634744896772883533554576941798148470759798293623243418155236105241297291456731097775219478576660801459984266217188778985816516964479259817027867320461924045673615320142806447693285292786978920615217442545060665489881917697222260639664622388769156675461533506927496823221806891562826799702114467543789243580013155587119050915473185941447111683709901901060762108644154223102046421621059847704726575352525069490018287399709407113587874335582944204851637856511109222931520900679188893094282178828293806625131831901501909195398286682399970982408906539862984084481401378781274199162118018689705923606232749665837116127599866803584391438002541677487321600024829218131001994315825580)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1075146929833856964442346071022697363988109047470057232005337991610457493291558801488133393553812717942172,9456637654499179947994139427510885085887378847,122767925149700321522620191544116865653408402688338134145693191903159943539931207920223045742363784611,44708187053592298375647662783465315346342399380872808038236295640038553984127710588174074141181992507529310196884261042238884,1075146929833856964441678145189461269359567264720226138295918264227152640334268926944762709315485926798841,72151889094237849622218312393149207285209044575214433611209327357688585524352794257108517433037637502983804663293,324959912532389180051198674041915882256233547258065701091853964200395692375585364038439410149562271740763172408458571328075707903]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2452259058107341201714538839567998166057153199403893202083884907379214746795699489727517568284740576354188073692249199490019490031870908585993402297418328090238507719434131556420834285611780516284451889568217751844629440718405787799002973790036570389316743767971164784683197641477056691992891394458673402502866811562047390188342750422515687518604456733895217931083378389904483292839767367718762648653146139721528849832095807946927092816878191544372847543023643130865495300013639176589646178411552002975539988274586492629033906447412584200949786778059565209853399593649495349022685341232762728243706360142463846575752458395426915242245493561822850186589480578731741745131880749012874925251106627411906354094861502366881336864682396432330285143883928410291472297135805157282882455159560438554606958527862172723231464038787787830593280927009678578209021397441948148229351017086704102216226142717731558448942778161667771963738965279971256335742621108242031191874679684366571380416506600064920136378266907982538918973924515601871968205007628779664157925717700825122722565415401764748793466965358742510525964882373730973768549984110007844570964794628745883511495701354955459347335477237334867872231790596421822242198764091088945348589801003193309903961663354746722461609875339227258601029078065584393237789615133738158102596405653220111216949153610817083302573320025714922331560715521648048669985464847375694420578934725487515619628353773798556864229212178907912073234038138660451032018619568736673579783829998208161890109412886288254276968651148502066092085405130139229885347604359774303061340153648134271051996727280410543890092191020449862490781366978449324844656006386643106459656715857097910983156055655585042401562794764993843399673215986719458342247830623813990491402207879297542978599971102698189445210810939046634366696620082635694298345467193574720857922591048034113418423589756443417106401826785601225105827384229401142862098152904417993889123715738051758924120924844449368906249893711137862628401666953757378088252696344119655346476017204753125149464581424645980489601025036944876682144079771821171742985750459572080157009729073232279482139281220444478321925796106745801042894626521365708403487375846333987126488883112382753009595763386904246676189631106433786360821160613690866425990106382946882701170449914283014896843530699455570755459526584974381639638996718978142346137304378534573900751825088684533920022758292702285844430477275892858046587074511055302030124941490985693223468519376326547791051494730232825510540341290867433506809248625934634747496497829944231385707593084207596351380292406521993642693211539143589723677903936699916533456880189239900303421769763988451451070581676327090027328470577063942894411365667666614844819769432)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [8478221253777267346905580640626936178885015575483586547835442355787029030045881440075225338328719,93546453385863492587046032743468177607261896849044,2351395859536136583422674713753171206083592229839304866697393357387190981076232617808978028915017939183216536098244071857928313878167,69453588510943373620183293551583593447563182260895426089672530814998935293560973986889205898675336856,3644649027684030463883810879129,4753961791635416667837070063259,4753999269073784573876213429916,5457542364940466110308552585872230876692686798484463898772398761481464110277862657567385953792942518942094773195974489759,5457542364940466148384213202894902456108445287695665378092983008731407278711522520769658702538694672308714644220130997920,1419778842146087140891611581848043551774332131831279112680150187223027199036103799654287935315699435606451010351201097042208588150434,134832714892794891364724915893480248397088736523940,26936109643867417779956117622109863,3733780708741528276416237975208,30505942508893287263506155704071852,18824324424095979590810715439773357,8238815992433585399974005860368593910776392951363335811448950620171164601943869365502253256212067664886085298,1069699889406013868998261847736,154206026214182859140728755763786561211,3288235946022119232128468530880,26774949675929781051597083178546881,69453588510943373013032568487642645541445481553108024646782620666035234319526351540349084485011224313,546329209269126762632302446688593689638892361587204096438724310781,297767842709465203823068113952579794689,4753999269073784576075235342088,163707095638139604796024345890849458317892827494159,42090544034732784305110724669764998114259838802572950930192926597826085440649274027055908428004108913756560537360,22068687851214777970012095779485458,37484250257424161011815332364728101,40891873363218994328236625460180775,281816538654496022417107622021683230507,69453588510943373620183293551583593447563182260895426089672530818322005283023263669148723549376198545,8478225339785099284375045765832095590139247284107978933394901284437303281397645442289884576462743,26936258217225494326579274665310105,282480259840117746647797676485285164954,40891873368057206435948964282644380,180786690887019920381739585985157642146,3268310416200443119517873321892,353595011656118440685056017081438386085,163707095676267180627118872789222260034974231312295,1408686131035609394901152291100224563089169591361248460580990714088685004238576714364174564172102575210439954681226013172216948176808,69453588510943373620227766760549595022692987732504230576884276277196726640596054484033854870552426409,69453588510943375320240904107131049753392761236056618515452883144265231642296519854611258992236804010,575683852328296256066430782615220398817205585050761060640854503289863346605877712091758540776778798053291,297767842471780715394615212848554457004,40891843652659822492663888360486830,38944762046103104120243892710258607,877076629774086410166747934271788569830662515753605264844727105456,70273907754908035337754254077104707406092584638695485263726342416359373415016066010812952568234358705,2009122807885328968551752281799727373203379,1005714842826345033913304609129405363432716697304661576249705909084773343880925722266253460213403524118502,59954191519077683841569337944633459877202373976064916151373290278685325853435850071654288902554920089242089317896614542037033493686316784358310319805268497908479999]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 105062673673051092399434839347863112596756706690406699814178957423833781826894854963891126743090373305848699707016971805716151962224277232538634583567148066593032219541158108430335761501555731923753897104637142441240277518639002355758476397017987240092988676364184867617275972582891562379450809072932535916317151913225490048800983138553703971709270578795796401558614628975317511646985216782298948418883479596000333170926367092053752956501633428723356280101521530348075188867280105070545055048563812373234626133442458708566798324827291977759043689067416455876127454724662012117371033831447819011786251567734121760832415763797908663215604843474463013097801107957301411568898283176066147084240805746254516015894660123438637542868169362460843375323469780475270580103332420371666831401796126485630980274650247325487693018034084044775233773525749313761806292446396970460765960984680066039434746271108633323233197309125226687974098459561174760459611974344050351892567802518063347861009842489923061860711621887275168522184027336299886250908662204989971116332390605411904514239683818142164032755583184367504546201116812528706331685136988375767091508849335908862846099463670694944460802031278701911536513480214124901491832731737433452985610055743796953018916896512693254940559633387543582542464253944696110521944390777228175631591170739995583909233040592130717423931988053770706314119326768611111072839359818611301184134205454667606377477676744093024985082968002818764955368648650728196842196838053905765546106130501296283257743100760200807252888659681472326986998637831792443946573842608630026628105321827647946770762677220017724013116606721986814136581017861936751016912085635991343916306912732553718073524116139218058404646234727860648092897803879990569756821972336844111950568224455292410169153646581528383399050482350150097371007392062092092788227662279362220186311003532166795305621418461059660230875532383891150513509620603407693072482739184961510489750519819477277032921482778337856052547664624767020319266635450615932752967960290793210050542001793274517352479785088939430472328511089159933718191735903468844342110004926842683543979303370865187753266263231877710669780390006379325385703030365652729344080174897501600971114390783760821697979803718936694946433714696090502761355935941761793694772605123480184023857148103261548328708342007409552592921448444182472609789021668891591555337263522260154468540596761662527527493907994714759933774965875289575603782386312386644563275873551840160926113053600753321755590494532029066002753321134634408933781430636818250301810851579099637592851412279580313853490229966908750730625838927330908277695585426727677877819538010510194013118671613083992567968093540437116681866105509338234369121091702297054940902444685024120259710161796271034091450298263569613368435996745985038458422636039633965543667063642974592099980529715850302205138147085888077709989575817627287363724153952486789015779548845762653082869077212919765988118173622892484567942807136534139222722350470362978037772060926779785252280383094549)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [4575714142751846661379519199312,66690577303360200516638482261790904947753847081882024176367698,1287211731689061386546633809990270787535718814485592157,29208918073456638319475421128964192,69453588510943373620183293551583674332341304322822687207458241383655348882544971408501171592387213410,38483182627592176467113230653382601406227707434711340227165074013037701112688454276919356554227589413128665938023,4697654129344748103895658160159799099497884865830329036426175689610070638679910661085246547305249439521814632,38483182627592176467113231648271915254355630285502354627308240187963840326174122640451901409383654587859214645353,4697654129345482357603314404021470621277470464878165875672602389117791116480693712517725606998837528610584682,4697654129344748103895657978034590453667122226479597650688590186698623381536985593525479560777954841633863791,573444107586028821276325407126310766270420060200954548290837335980438319727206879854337784542695637760112,4337688096331189556072227534473139706643592760509817360543608191514353637728785130731250239206330115857677176260985469044,4660951425692861371980058262867139917882398015179318675978634997837647862992098746135271532041970120067758197,4660951431707867745101499947433939858441220980845797503469794890151849724270783449525559732665672177180326006,4697654129344748103895657735134273635020084309317172976703580891003886498052014322505627061585354959597189239,949721224271899928650461451593612421449102306025363620437618899066612674423454733766971831679906067101816,38483182627592176467113230156059364996441065279329092080344233912581550315340736836455379661068092400595290404986,4697654129344748103895657795901964781082615661258162065473963878971310764010811513105340931146824500453161083,949721224271920300006328270943217687019940492530733454502449665153103575349815090673592637285938558515324,281815159004974888111431009471082805375,568963797815901824353210442794756832877939813248477383376527945118329753969261280961143701784423246706817,63885055905577608546697767890405101418253585414615618861418551200443974525609079172944635489644353906451373209730,16459175101320079841141851088144009544274655367,12316335193099389926622945467888263183578626178590798221638019650014394166871990606294696044116110,2562385144975188253885523998615278224274663747221566186957716822581970829564163442987636574773362046070012681361641552022,29856964834787577506092983079450775,4660951425692861371978566232397630105604656152870879420416511315609242306160947577769504226784737764078368920,70273907754918976570609217346098216316245657250945419799477808435497015575898800260476952217324206233,69453588584277665357648119863985045057616275372853993138849911976267416872272786465460492654616885402,568963797815975159639715826889181471392788052650093046936108885291209216724804672879661299346637139851419,8478221261734560724124580091697660786208358460367542395143618272632692757489769939516205205403804,79516918633816590624757487460199828515640252640358296618517705897233172391645947084631821091523221883386851342494,9853439018090428861991809268280757943561596936694257347547510078120262485618636007464053559262289553178867871,9633263150955381996877170462331757597245126697734102359668701549539117889514141465889331778163717487269623968,9780047062378746573620262999631091161456106857040872351587907235259880953583804493605812965562765531209119905,75759250501384472633430338871375566664392285516903466885884633052855651202925488799311975943263558388686373632163,620619780107341603640916986545874557717941362399883739030222200945549360150371266007960333248482763385674303174457508,8478221257755974832846286954454602801033791739563893188764836533108980942344493963415938201139366,5376637732640971327893898996010802765215825240380402442948477909746068385248108037811482130559413334400530420689480562856,75759250501384473033948279461684651610272562792958497509434434922011653447585455088802776709953778626557351409836,591068576128544780360652820672604866869884979449143934863573398184532597406221016187383696096176898966167049266641069,91052789640346648619218909250911355855786843215996363067742662016165321347738218368470484853180184751,26936159154215434277492537510377820,38182514079275920025455618457879484912270390762116492945755660269866849790535272559548713657049642018056486107486,38182514079275920025455618457879484912270390762116492945755660269866849790535272559548713657049642022455606360415,4660951425692861331232375300078583687607607022281670513739920366632145007680991174164672584041366736655726944,568963797081648111722702062992445899728989463480062677648002673542511314349336412322937803169750380034401,4660951425692861331232375300034116810579881684828673455292438632634122373357729099317687825386626676112341347,38182514079275920025455618457879484912270390762116492945755660269866849790535272559548713657049642018056217672036,38182514079275920025455618457879484912270390762116492945755660269866849790535272559499193637626587582201291979109,12359313232959519141570911742412622346833884309687073257839,8478221253777267383959049196568118714427730778263717060881838778020005307588181226414487103453619,522114764616355401782363735774003082113528783902918222120815355767108129500619601004470970098529129362794377744857526,1131140548388302069704521376841239016043594162695667345936818688677781786619392070352296319403228961814970,38182514079275920025459694519975083870134855322455228544098650164448417606878231587953362323717126564118945446331,164841472743460673455590345133459421630,568963797081648111722823509453649943700886890051403529080794039576469120149546597418694360720616215132607,568963797081648120675127432052866597373597952798502588018897526090483124938095749058263732245514481154497,38182514128550852567871487568893116210676391527500504795436356458002057285903958817064657344727917453286016399814,29856964829951874227634466380626375,72151925796941501508868753020834387399512798859776161920448094881769071801958891970987739675922750093083642280392,1034939117892732829528184439628747518527401432486274468411396567148537119316342493041744001526,522115065284854447754337649829740804003078951972227893343172399661027649191775138981188620629248715816417849633782266,824295518709942892859730410390385442738086052226011779199772683571159624023069833671119992353622121888251,464428273222449765678948933115374695347664124096222863665562772569932782391946958990250866530749963798989856779070263786910962336447776072823303934706059332335203105279]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 696282443870142566167357332688787088205858629645097747485537001552372491037166870775958291032206204549119915661272315833617071499299866819865320184251687942782842496181019286660373219173036456253125286581686814448076393643479230522806121660519279439041281479916741795095260496070094567449833110554522439743146329189865844256633462724396002989649119225901194465255385996888295312483868234047121978636496587143918457615442846336798069356856743845621163273107678991698138091625053594508870098552722790304110777994566886078084323221722042533701827919679333343069130422677971295518050762914198924566362371637241864237172689876166200627538354203549616363078098049256791027197024536658602765378128595141622165147886494258551448842620625206244740528921435776454664350502648980270460019000354973232485778973960501121718405980774013797689123932575652035553625063391283785019529015501171123512365250277282742877555729549815543076217366031932394107155191407781576531070786077172942643563020507180007508167059331467541902686245891715267923054688266964927072912284250813373521605396159819618415098070647620334044876401159788806923816985884706910450079367701954283169490122416623100086415921354475022240817978388098579291899297091238517971348482256598677733489317421345618865157992265757503735315622379033671025094716957929539956354126560001023302536547453775917606504904579443113214679567795037406789995958302400743413828225968930037271855804412955671169966024012055271891138397642738346414719918215236953461905870818704717119481876656816865538855794871012272341221845466182803223742742325913360166654912892632221819491077379177347214525165096295253976854647199484578199341516641291817795052572803925715673520702296943516826611755014207465109696509006741577339782996873760015504363227887198027577781194526970981898763858312026465942320084695541415141655034153626561868615336550720534233474266552240971514960989890893643622863097729972531472931114863646858015769550979138343903278338869783197949844204148202317378780422533993720801229823712151482327732302430793580055658500130994089044599006652462994727370200539613383638899748711724772043360376473072659318969463930279709104196090660856608343457983152778302818893387132394710892702837653435439922054867149086875480026600461677310845506090938355989414570909077811905683095520951920261042718809635822534282732885017980774606298815915905248184878084603389797359398599835869783038357615974399909882527082988084707782790816703980042918678441199208768230622094915090625538589131990256194241188037016136567106429007675566178165022543210467711400119545567361077342230818825612847458163980684989476576448671008798436320371260370480332415378106876763734277209759510134401458971160727653507348909174389021591894076277741700258637103879257678789608796527508565229239499895974878644320848835559935502953049496744584428854255831740158892507120034700736645731087501396025651043209984823391305211691481197924593586246393104063592237343663087070385681139631124534882112318157255867299073167419988261514295623363686237841711600017517546011381442959124178153960787207198717334810083686438700931630322682425876939657646089885193945909181804622573036850517812188394332902179339925248551741362427548656)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [38182514079275920025455618457879484912270390762116492945755660269866849790535272559519003097139828584980267776525,38182514079275920359244335530191260527032801114141848925584471448134641093798696120031604061327335622599791196693,8478221253777267213510379962147179452601000900513975578028106346598350786478699218147291611380304,69453588510943373013025154173882556097869046303935079611293422869675488094833272244949283957834365534,69453588510943373013025154173882556097869046303935079610802686692590939020450895456564402673269455459,115932766634753409258956129322042686535731656846560552533963485636252654040233639857322556423586036327,1034939117892732814148443254439272822407916878222094912107215300410667960048483165025121450620,69453588510943373013025154174545164221639951796755277231025721145759456974828826259245678204186376832,2662075681685684695470428219594894841397437861581379612724175367624511987611838929974674738891844367977100832484853319254887618427524,15578148459308954308956952320293523,69453588510943373620183293551583660852367970747502790239772198349072666319467031017044499093988162241,1263255766746556273938496627082549890661079,38182514103915027502498600784067308900285162347402823215762779324181492858998229286288014720384761763072745519838,1034939117892732814148443254439272822407916878222407198778531041376391808438606087995508505577,69453588510943373559474890669529640866108119734587721375239915824988791055432753430828632373123464190,18905107380053956072652599941676031]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1060497357608986453555180495851823623979604963179656132966889769485396748177747312067767384271838973723353885331064785143470994731290418086396123627743120827889120712091251343593574638837709560506757543385829180135305454966394237611116112434597411692037305277364655760691678274575978071019936831195586267792017239326845820272829287615509460202749371138964825464350979490408154938131586451063722602853967512332137132952103980911587930835454263815714334360631336566862571425856369477184033864782906796203445563880254708815090522876989716603458329440792659962633713004013104004302144555500822618274344798846287436825258587118803435808250213215198809079475018294569621787805901860348455793464158866495283879195651816691790212746810515011614068538688793081154556347939266391952953945534570380428506996638864352667422456883615139249502318580839036890428582278595196468137167249313406756115032616922428681865863928094386862636505395034380956480656440725009318545798989342142881458594355966224811161651121626157559854327874537007497104606351337518892005527147875977815460202059182299635692459018624200911415652984187548866868934645623166559883097559567649138781281429537933664547961789376499826951547470793510833801151388803813608141929682763135921004233749995021011175114184348432519668414125368125266212574980252094149517936245905009639292292723378720347287123817060292941463306548092467369128168793046271959848547894883419905219860289622990075418843373212546901296279247009276991840511947483359872742127579462098390599976192328457628220256278518523806349224308239517377332476573626472768596952403096624587150889817461422046332280098607695040670339582177058963909041622321974891253881607590765783873553953901465405297971828869048481607155295931794703533780725558988924593826330498674887141969669960931319084875155333063597558474967264248130880436284906198955316677085649502998372692024763161619870496206650502785519865982951295077345825138468932552255519604585678629631115908047351489786745731739777484141811638982077805398385688404172032055150961311595485226671206657829391437332086151474237397714591614381460340562112518464460896572643609498490709464046207947984428660805760153305534494107825298823364174501295078373563332418065401197802884983221092816149519490375355276603077234853959637463998271749833864176640208525256402686107947001858633078487215653579106899760859252873859217961333763156016114335275536473227529797421739859072096992697877644024105132810982783884031941320846531167430321090082912187574078678359867784605507295899936420503608041184954066485510321687177670283676319356881353248178420542939450587698748386385413483554219822251476353102267030780371034789522525873789246287145944725963226405720540846538810032096955189160936048479259564950986138275197726307766077571809173799264374501242475260067593442976301838438965255171624317244393042602640577379780672534957185087881962452836345878631667273496722990770518924959826124317688793551048347335963063905601362603407613827327267187701274061725548638856750555237338465022251067792094311451101552520515442629913279892619266856)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [126335341539640236102104889457919045704091415798595570325263207421120346549087230738152524]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 77 s22 15360 (Replay.Compact.unpack 77 15360 6030661536805879343795518719197985923505589439577153391034147162507517978721446305046273159664993410308110601098871682021903360008139846399206852814618471066991088816260324298698040197953330508702319754639154090317523208372901612447313029734835233696743552945959421085869943945667327689658999370045144683232173370467337819166311779650013426235281888056504149419595059628643299398093207012785416012919090096114528)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525367594646634398010165652184312814815628412736233331804781006427652104 := by
  have h := step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))) 15436
  rw [show get s23 15436 = 32566525367594646634398010165652184312814815628412736233331804781006427652104 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525367594646634398010165652184312814815628412736233331804781006427652104)
    (b1 : f 1 = true)
    (b8 : f 8 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = false)
    (b36 : f 36 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = true)
    (b61 : f 61 = true)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525367594646634398010165652184312814815628412736233331804781006427652104 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525367594646634398010165652184312814815628412736233331804781006427652104 : Nat).testBit z.val → z.val=3 ∨ z.val=17 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=64 ∨ z.val=72 ∨ z.val=99 ∨ z.val=113 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=183 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b9,b13,b20,b22,b32,b36,b49,b56,b61,b63,b65,b76,b77,b84,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
    exact eq.mpr (j11.mpr trivial)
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
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j10.mpr trivial)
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
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j9.mpr trivial)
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
  exact block27 (total t p u) result b1 b8 b9 b13 b20 b22 b32 b36 b49 b56 b61 b63 b65 b76 b77 b84 b86 b91 b112 b113 b125 b127

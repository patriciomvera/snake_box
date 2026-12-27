import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 37934560485379) (.fork (leaf 643768717489364360317315907589) (leaf 4243717)))) (.fork (.fork (leaf 4342021) (leaf 8246941245443)) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 648721082183211673325238550535) (leaf 4210951)) (.fork (leaf 40133315338247) (.fork (leaf 40133852209159) (leaf 40133315338245)))) (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 653673445696395303623195672580) (.fork (leaf 4227337) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293)))) (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 25839664226311) (leaf 43431850270727)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 20, 68] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 43433863536647) (leaf 668530540958600925356459376646)))) (.fork (.fork (leaf 61028197326863) (leaf 4342031)) (.fork (leaf 9346855575561) (.fork (leaf 18143082831885) (leaf 44531361898509))))) (.fork (.fork (.fork (leaf 79715733987341) (leaf 79716807745551)) (.fork (leaf 79716807745545) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673463561658670717739598970888) (leaf 4227345)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801)))) (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801122309))))) (.fork (.fork (.fork (leaf 683387635040142857783157604356) (leaf 683387635040034771392100712452)) (.fork (leaf 683387633859443150674689409028) (.fork (leaf 64327134912533) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (leaf 30238247673863)) (.fork (leaf 47832446984199) (.fork (leaf 18143619768341) (leaf 693273020434023940974270644232)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 2, 26, 42, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 26, 74] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 51129505521691) (.fork (leaf 703197093815532109814848192524) (leaf 4243741))))) (.fork (.fork (.fork (leaf 4325661) (leaf 34636831121435)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))) (.fork (.fork (leaf 53328528793625) (leaf 53328528793617)) (.fork (leaf 53330676293663) (.fork (leaf 53328528777241) (leaf 53328528777233)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649)))) (.fork (.fork (leaf 70925010083873) (leaf 54428308889603)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078338053))))) (.fork (.fork (.fork (leaf 30239724199943) (leaf 56628540203047)) (.fork (leaf 56628540137479) (.fork (leaf 34638307647527) (leaf 32438747504683)))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505637)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [27, 3, 51] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621)))) (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))))) (.fork (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662)) (.fork (leaf 4210991) (.fork (leaf 4358447) (leaf 4374831)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 35737416605713) (.fork (leaf 32439284441139) (leaf 63225610018867)))) (.fork (.fork (leaf 31339772813363) (leaf 64325255864341)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141591779518863261732))))) (.fork (.fork (.fork (leaf 762625468075538427215415115796) (leaf 4227381)) (.fork (leaf 4358453) (.fork (leaf 34638307680279) (leaf 767577834835439090877182820374)))) (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276902)) (.fork (leaf 35738356228151) (.fork (leaf 35737953558581) (leaf 31339772813337)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 58] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 35737953542169)) (.fork (leaf 772530199529254877038446444568) (leaf 4325689))) (.fork (.fork (leaf 67624193450011) (leaf 35738222026797)) (.fork (leaf 33539064504365) (.fork (leaf 35738221977645) (leaf 68723839311917))))) (.fork (.fork (.fork (leaf 68723570810925) (leaf 35738356244535)) (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 35738356146207)))) (.fork (.fork (leaf 34638576148527) (leaf 34638307647519)) (.fork (leaf 787387293610796814962434359326) (.fork (leaf 4358463) (leaf 35738356228129)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20, 12, 60, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4358465))))) (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 46734143692805) (leaf 46734412128261)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 802244386511814693860875452420) (leaf 44535388905541)) (.fork (leaf 48933972287557) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4342085) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 47833655336967))))) (.fork (.fork (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)) (.fork (leaf 48934106505287) (.fork (leaf 4391239) (leaf 48933166948361)))) (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 4] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4342089)))) (.fork (.fork (leaf 4391241) (leaf 50033081294923)) (.fork (leaf 58829174317131) (.fork (leaf 817101480593356630685620125706) (leaf 817101480593356629586108497930))))) (.fork (.fork (.fork (leaf 44535523156043) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 822053845287203943693542785036)))) (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4292941) (leaf 4309325))) (.fork (.fork (leaf 4342093) (leaf 4391245)) (.fork (leaf 52232104534087) (.fork (leaf 61029271330891) (leaf 52232104534031))))) (.fork (.fork (.fork (leaf 52232104501263) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)))) (.fork (.fork (leaf 53332689952847) (leaf 4211023)) (.fork (leaf 4292943) (.fork (leaf 4391247) (leaf 44535523156041)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53331750412365) (leaf 44535523155985)) (.fork (leaf 53331750412361) (.fork (leaf 44535523123217) (leaf 53331750412305)))) (.fork (.fork (leaf 53331750395977) (leaf 44535388905489)) (.fork (leaf 53331750395921) (.fork (leaf 53331750363153) (leaf 836910939368709853920291733522))))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4211027)) (.fork (leaf 4276563) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540)))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 4243797)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 53332690018391) (leaf 4211031)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332287348821) (leaf 48934106603593)) (.fork (leaf 53332287348809) (.fork (leaf 53332287332425) (leaf 53332287332377)))) (.fork (.fork (leaf 48933972287513) (leaf 53332287234073)) (.fork (leaf 52233044189211) (.fork (leaf 52232909840411) (leaf 67626341195803))))) (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 53332555817045) (.fork (leaf 53332555817037) (leaf 68725987057755)))) (.fork (.fork (leaf 68725718605901) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 68725718556749)) (.fork (leaf 68725718491165) (.fork (leaf 70926889394269) (leaf 53332690034775)))) (.fork (.fork (leaf 53332690034767) (leaf 53332690001999)) (.fork (leaf 53332690001951) (.fork (leaf 53332689936415) (leaf 52232909938767))))) (.fork (.fork (.fork (leaf 866625127531762202371785605150) (leaf 4211039)) (.fork (leaf 53332555800609) (.fork (leaf 70925010313249) (leaf 70925010280481)))) (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 64, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4260193) (leaf 4292961))) (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4366867) (.fork (leaf 124801482793059) (leaf 124801751228515))))) (.fork (.fork (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4391267)))) (.fork (.fork (leaf 57731139264581) (leaf 57731273482279)) (.fork (leaf 891386950410734484999266664488) (.fork (leaf 4276585) (leaf 61030076801099)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 20, 116] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 59930564993069)) (.fork (leaf 68726792429613) (.fork (leaf 68726792233005) (leaf 61029808201775)))) (.fork (.fork (leaf 4334095) (leaf 67627817787491)) (.fork (leaf 64329148555347) (.fork (leaf 67627683438675) (leaf 68727329415221))))) (.fork (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 921101138131064978430174593076) (.fork (leaf 4325749) (leaf 4301323)))) (.fork (.fork (leaf 137997233135739) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 70926889607285)))) (.fork (.fork (leaf 68727732084829) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4292989))))) (.fork (.fork (.fork (leaf 4358525) (leaf 4235779)) (.fork (leaf 70926889394241) (.fork (leaf 74225961426947) (leaf 80823165411331)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4571523) (leaf 4596271)) (.fork (leaf 81922811273347) (.fork (leaf 108311090339971) (leaf 90719709601923))))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221)))) (.fork (.fork (leaf 4571525) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 83022725570691)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (leaf 109412615250051))) (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 92919001325703) (.fork (leaf 84122371432581) (leaf 92918464454789))))) (.fork (.fork (.fork (leaf 92919001325701) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261243017) (leaf 970605443289473469417939566600)))) (.fork (.fork (leaf 88520954880137) (leaf 4456841)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113811198713999) (leaf 113811198697607))))) (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985452865374135659451705769998)) (.fork (leaf 114912857825423) (.fork (leaf 4456847) (leaf 4489615)))) (.fork (.fork (leaf 4571535) (leaf 114909770817673)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 4424081)))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (.fork (leaf 119311307055253) (leaf 134704470073493)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 118207768879239)) (.fork (leaf 1005271996146404660473263865878) (.fork (leaf 119311441272983) (leaf 4456855)))) (.fork (.fork (leaf 4522391) (leaf 4538775)) (.fork (leaf 119307817394313) (.fork (leaf 101715631349785) (leaf 1010224360840251973481186525208))))) (.fork (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)) (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)))) (.fork (.fork (leaf 1010224360840251973481320841352) (leaf 106115288539289)) (.fork (leaf 4424089) (.fork (leaf 4473241) (leaf 4538777)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 92, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571545) (leaf 86322065858587)) (.fork (leaf 120407060602907) (leaf 120407194820635))) (.fork (.fork (leaf 120406926319643) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 121508719730843) (.fork (leaf 1020129090227928585098253926428) (leaf 4489629)))) (.fork (.fork (leaf 87421577519247) (leaf 105014032031887)) (.fork (leaf 88521357598865) (.fork (leaf 106113677910169) (leaf 88521223381137)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 94, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106113677893785) (leaf 106113677893777)) (.fork (leaf 106113677861009) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 127004935774343) (.fork (leaf 1044890913106887354177939357734) (leaf 1044890913106860332580175134758)))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4473255) (.fork (leaf 4506023) (leaf 4555175)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571559) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)))) (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 136904835539113) (.fork (leaf 4424105) (leaf 4456873))))) (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 102816082665643)))) (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))) (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 105015105904807))))) (.fork (.fork (.fork (leaf 105015105872015) (leaf 131404458746023)) (.fork (leaf 105015105871919) (.fork (leaf 131403384938639) (leaf 131404458745999)))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371882249584611865968686)) (.fork (leaf 4407727) (.fork (leaf 97318524526761) (leaf 106114751783085)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766697) (leaf 97318390276241))) (.fork (.fork (leaf 132503030833321) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 133603213615283))))) (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)) (.fork (leaf 4424117) (.fork (leaf 4571573) (leaf 106115288703145)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 101716973658265) (.fork (leaf 136901614280873) (leaf 136901614280857)))) (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 136901614182553) (leaf 105015911276699))))) (.fork (.fork (.fork (leaf 106115557187757) (leaf 103916399665325)) (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 103915996946589) (leaf 106115691405487)) (.fork (leaf 140200686117051) (.fork (leaf 106115691307167) (leaf 140200686117039)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140200686117023) (leaf 140200551768223)) (.fork (leaf 141304358510783) (.fork (leaf 106115691389089) (leaf 1109271653573446052925511303232)))) (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4571585) (leaf 4596271)))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 125908377247941)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876)) (.fork (leaf 121510330736837) (.fork (leaf 4424133) (leaf 1124119076506712518494186946630)))) (.fork (.fork (leaf 4538823) (leaf 4587975)) (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682))))) (.fork (.fork (.fork (leaf 114912858317003) (leaf 4440523)) (.fork (leaf 4489675) (.fork (leaf 4538827) (leaf 4587979)))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 4424141)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4587981)) (.fork (leaf 131405532717199) (leaf 1143928535577245169356555534414))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 132507191877839) (leaf 4407759))))) (.fork (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 132505178595529) (.fork (leaf 132505178595473) (leaf 132505178579089)))) (.fork (.fork (leaf 132505178546321) (leaf 1148876064014398190837610709072)) (.fork (leaf 1148880900271092483464258715728) (.fork (leaf 4424145) (leaf 4538833)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4587985) (leaf 120410953392339)) (.fork (leaf 1153833264669805403740172337234) (.fork (leaf 4407763) (leaf 1158785629363652716748094996564)))) (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660)) (.fork (leaf 136905641107669) (.fork (leaf 122609976631447) (leaf 1163737994057486516208356474966))))) (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568221270)) (.fork (leaf 136905775325399) (.fork (leaf 4407767) (leaf 136903762043093)))) (.fork (.fork (leaf 136903762043081) (leaf 136903762043033)) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 122610379350171)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 75] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 121510733439131) (leaf 121510733373595)) (.fork (leaf 138003676356763) (.fork (leaf 121510733455565) (leaf 121510330736797)))) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 1178595087991454503742496538716)) (.fork (leaf 4424157) (.fork (leaf 140202699612375) (leaf 140202699612367))))) (.fork (.fork (.fork (leaf 140202699579599) (leaf 140202699579551)) (.fork (leaf 4563499) (.fork (leaf 127008828317795) (leaf 127008828055651)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4588003) (leaf 128108474425541)) (.fork (leaf 128108608643239) (.fork (leaf 131407143526567) (leaf 127008828350631)))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404841)) (.fork (leaf 136904835915945) (.fork (leaf 136905372803301) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 141303956250857) (.fork (leaf 131407411962059) (leaf 132507057873069)))) (.fork (.fork (leaf 130307900154029) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 140203907735787)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058031) (leaf 140203907735759))) (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 140203773452463) (.fork (leaf 141304358904047) (leaf 132507057856721))))) (.fork (.fork (.fork (leaf 141303419347153) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 135806129692899)))) (.fork (.fork (leaf 138005152948451) (leaf 135805995344051)) (.fork (leaf 133605898215603) (.fork (leaf 136905641320661) (leaf 136905641320629))))) (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641074869)) (.fork (leaf 1238016210652010589123188785268) (.fork (leaf 4424181) (leaf 140204444672243)))) (.fork (.fork (leaf 136905775538391) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 141304358969591) (leaf 136905775456441)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [113, 105, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [123, 124, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 92] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905641238745) (leaf 136905641107641)) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4588025) (leaf 140204713140347)))) (.fork (.fork (leaf 140204578857083) (leaf 140204578791547)) (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 4465183)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578824383)) (.fork (leaf 140204310388927) (.fork (leaf 140204310257855) (leaf 140203773386943)))) (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 4432411)) (.fork (leaf 141304358969585) (.fork (leaf 141304358969537) (leaf 141304358904001))))) (.fork (.fork (.fork (leaf 141303956250817) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085)))) (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1318945)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 111, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 10 (by decide)),⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1450033) (leaf 1515577))) (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279))))) (.fork (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1679437) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1892455)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 37 (by decide)),⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 2007157) (leaf 2023543)))) (.fork (.fork (leaf 2072701) (leaf 2089087)) (.fork (leaf 2105473) (.fork (leaf 84122370514961) (leaf 137998441078801))))) (.fork (.fork (.fork (leaf 99516070404121) (leaf 138000454344751)) (.fork (leaf 138003004481621) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 1204235) (leaf 1204363)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11678081070)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 11 25 (by decide)),(uniqueC h sub rfl (by decide) 22 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 1 8 1 (by decide))⟩,⟨(jointC h 4 0 19 0 (by decide)),⟨(jointC h 4 1 19 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12886040640) (leaf 13691347020)) (.fork (leaf 13825564750) (.fork (leaf 14228217940) (leaf 16107044875)))) (.fork (.fork (leaf 16107266160) (leaf 9866182672)) (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 95667175669776))))) (.fork (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 105562780467216) (.fork (leaf 13087408144) (leaf 112159850332176)))) (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 131951059927056) (leaf 1204259)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 1 37 0 (by decide))⟩,⟨(jointC h 4 1 38 0 (by decide)),⟨(jointC h 4 1 41 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 55 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩,⟨(jointC h 7 0 16 1 (by decide)),⟨(jointC h 7 0 19 0 (by decide)),(jointC h 7 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩,⟨(jointC h 7 0 31 0 (by decide)),⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩,⟨(jointC h 7 0 42 0 (by decide)),⟨(jointC h 7 0 55 0 (by decide)),(jointC h 8 1 16 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1335443) (leaf 11275493416)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526)))) (.fork (.fork (leaf 12886106176) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13691412556) (leaf 13825630286))))) (.fork (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16107331696) (.fork (leaf 11274616867) (leaf 11275624488)))) (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12215148598) (.fork (leaf 12886237248) (leaf 13691543628)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 16 1 (by decide)),(jointC h 8 1 19 0 (by decide))⟩,⟨(jointC h 8 1 22 0 (by decide)),⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 32 0 (by decide))⟩,⟨(jointC h 8 1 32 1 (by decide)),⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩,⟨(jointC h 8 1 55 0 (by decide)),⟨(jointC h 16 0 19 0 (by decide)),(jointC h 16 1 19 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩,⟨(jointC h 16 1 26 0 (by decide)),⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 1 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13825761358) (leaf 16107044899)) (.fork (leaf 16107462768) (leaf 95668786282536))) (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 105564391079976) (.fork (leaf 11274838056) (leaf 13087604776))))) (.fork (.fork (.fork (leaf 112161460944936) (leaf 113260972589096)) (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 131952670539816)))) (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 105564793733166) (.fork (leaf 11677491246) (leaf 13087653934)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩,⟨(jointC h 16 1 55 0 (by decide)),(jointC h 19 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 19 0 25 0 (by decide)),(jointC h 19 0 26 0 (by decide))⟩,⟨(jointC h 19 0 31 0 (by decide)),⟨(jointC h 19 0 32 0 (by decide)),(jointC h 19 0 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 19 0 37 0 (by decide)),(jointC h 19 0 38 0 (by decide))⟩,⟨(jointC h 19 0 41 0 (by decide)),⟨(jointC h 19 0 42 0 (by decide)),(jointC h 19 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩,⟨(jointC h 22 0 31 0 (by decide)),⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 131953073193006)))) (.fork (.fork (leaf 12080144436) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 117659824472116) (leaf 131953475846196))))) (.fork (.fork (.fork (leaf 12214362166) (leaf 112162400469046)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846)))) (.fork (.fork (leaf 131953610063926) (leaf 12885450816)) (.fork (leaf 13087801408) (.fork (leaf 112163071557696) (leaf 113262583201856)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩,⟨(jointC h 22 0 41 0 (by decide)),⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 37 0 (by decide))⟩,⟨(jointC h 25 0 38 0 (by decide)),⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 37 0 (by decide))⟩,⟨(jointC h 26 0 38 0 (by decide)),⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 55 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩,⟨(jointC h 31 0 32 1 (by decide)),⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 131954281152576) (.fork (leaf 13691805772) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (leaf 14227767363)) (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 14362894422))))) (.fork (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 117661435084876)))) (.fork (.fork (leaf 131955086458956) (leaf 116562057658446)) (.fork (leaf 131955220676686) (.fork (leaf 117661971955796) (leaf 131955623329876)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩,⟨(jointC h 31 0 55 0 (by decide)),⟨(jointC h 32 1 37 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩,⟨(jointC h 32 1 41 0 (by decide)),⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 1 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩,⟨(jointC h 37 0 38 0 (by decide)),⟨(jointC h 37 0 41 0 (by decide)),(jointC h 37 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 37 0 55 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩,⟨(jointC h 38 0 55 0 (by decide)),⟨(jointC h 41 0 42 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131955757547606) (leaf 2236427)) (.fork (leaf 2236555) (.fork (leaf 2482187) (leaf 2482315)))) (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2629771) (.fork (leaf 2695179) (leaf 2695307))))) (.fork (.fork (.fork (leaf 2727947) (leaf 2728075)) (.fork (leaf 2891787) (.fork (leaf 3285131) (leaf 3350667)))) (.fork (.fork (leaf 3481611) (leaf 3481739)) (.fork (leaf 3580043) (.fork (leaf 3678219) (leaf 3678347)))))) :=
  ⟨⟨⟨⟨(jointC h 42 0 55 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 1 7 0 (by decide)),⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 1 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 1 31 0 (by decide)),⟨(endpointC h 4 0 35 0 (by decide)),(endpointC h 4 1 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 1 37 0 (by decide))⟩,⟨(endpointC h 4 0 47 0 (by decide)),⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 19 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩,⟨(endpointC h 4 1 25 1 (by decide)),⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3776651) (leaf 3793035)) (.fork (leaf 4071435) (leaf 4071563))) (.fork (.fork (leaf 4137099) (leaf 21543125008)) (.fork (leaf 23690608656) (.fork (leaf 25569656848) (leaf 28522446864))))) (.fork (.fork (.fork (leaf 29327753232) (leaf 30133059600)) (.fork (leaf 33354285072) (.fork (leaf 33891155984) (leaf 2236563)))) (.fork (.fork (leaf 2482323) (leaf 2531475)) (.fork (leaf 2547859) (.fork (leaf 2629779) (leaf 2695315)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 1 38 1 (by decide))⟩,⟨(endpointC h 4 0 55 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩,⟨(endpointC h 7 0 47 0 (by decide)),⟨(endpointC h 7 0 61 0 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 25 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩,⟨(endpointC h 7 0 55 1 (by decide)),⟨(endpointC h 7 0 59 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 22 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩,⟨(endpointC h 8 1 26 0 (by decide)),⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2793619) (leaf 2891923)) (.fork (leaf 3121299) (.fork (leaf 3350675) (leaf 3481747)))) (.fork (.fork (leaf 3580051) (leaf 3678355)) (.fork (leaf 3776659) (.fork (leaf 3858579) (leaf 4071571))))) (.fork (.fork (.fork (leaf 4137107) (leaf 2236451)) (.fork (leaf 2236579) (.fork (leaf 2465827) (leaf 2482211)))) (.fork (.fork (leaf 2531363) (leaf 2629667)) (.fork (leaf 2629795) (.fork (leaf 2695203) (leaf 2695331)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 41 0 (by decide)),(endpointC h 8 1 47 0 (by decide))⟩,⟨(endpointC h 8 1 61 0 (by decide)),⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩,⟨(endpointC h 8 1 37 1 (by decide)),⟨(endpointC h 8 1 42 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩,⟨(endpointC h 16 1 7 0 (by decide)),⟨(endpointC h 16 0 21 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩,⟨(endpointC h 16 1 31 0 (by decide)),⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2727971) (leaf 2891811)) (.fork (leaf 3285155) (.fork (leaf 3350691) (leaf 3481635)))) (.fork (.fork (leaf 3481763) (leaf 3580067)) (.fork (leaf 3678243) (.fork (leaf 3678371) (leaf 3776675))))) (.fork (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 4137123) (.fork (leaf 17651007528) (leaf 18322096168)))) (.fork (.fork (leaf 19127402536) (leaf 20335362088)) (.fork (leaf 20738015272) (.fork (leaf 21543321640) (leaf 22080192552)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩,⟨(endpointC h 16 1 7 1 (by decide)),⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩,⟨(endpointC h 16 0 31 1 (by decide)),⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩,⟨(endpointC h 16 1 59 1 (by decide)),⟨(endpointC h 19 0 2 0 (by decide)),(endpointC h 19 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 13 0 (by decide)),(endpointC h 19 0 22 0 (by decide))⟩,⟨(endpointC h 19 0 25 0 (by decide)),⟨(endpointC h 19 0 31 0 (by decide)),(endpointC h 19 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22348628008) (leaf 22482845736)) (.fork (leaf 23690805288) (.fork (leaf 25569853480) (leaf 26106724392)))) (.fork (.fork (leaf 26912030760) (leaf 27448901672)) (.fork (leaf 28925296680) (.fork (leaf 29327949864) (leaf 30133256232))))) (.fork (.fork (.fork (leaf 30938562600) (leaf 31475433512)) (.fork (leaf 33354481704) (.fork (leaf 33891352616) (leaf 34294005800)))) (.fork (.fork (leaf 18322145326) (leaf 21543370798)) (.fork (leaf 22080241710) (.fork (leaf 22482894894) (leaf 23690854446)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 37 0 (by decide)),(endpointC h 19 0 38 0 (by decide))⟩,⟨(endpointC h 19 0 47 0 (by decide)),⟨(endpointC h 19 0 61 0 (by decide)),(endpointC h 19 0 1 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 7 1 (by decide)),(endpointC h 19 0 11 1 (by decide))⟩,⟨(endpointC h 19 0 22 1 (by decide)),⟨(endpointC h 19 0 25 1 (by decide)),(endpointC h 19 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 37 1 (by decide)),(endpointC h 19 0 41 1 (by decide))⟩,⟨(endpointC h 19 0 55 1 (by decide)),⟨(endpointC h 19 0 59 1 (by decide)),(endpointC h 19 0 62 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩,⟨(endpointC h 22 0 35 0 (by decide)),⟨(endpointC h 22 0 38 0 (by decide)),(endpointC h 22 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25569902638) (leaf 26912079918)) (.fork (leaf 28522692654) (leaf 30133305390))) (.fork (.fork (leaf 33354530862) (leaf 33891401774)) (.fork (leaf 18322194484) (.fork (leaf 21543419956) (leaf 22080290868))))) (.fork (.fork (.fork (leaf 26912129076) (leaf 30133354548)) (.fork (leaf 33354580020) (.fork (leaf 33891450932) (leaf 18322210870)))) (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 23690919990) (.fork (leaf 25569968182) (leaf 26912145462)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩,⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩,⟨(endpointC h 25 0 7 0 (by decide)),⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩,⟨(endpointC h 25 0 55 1 (by decide)),⟨(endpointC h 25 0 59 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩,⟨(endpointC h 26 0 47 0 (by decide)),⟨(endpointC h 26 0 61 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28522758198) (leaf 29328064566)) (.fork (leaf 30133370934) (.fork (leaf 33354596406) (leaf 33891467318)))) (.fork (.fork (leaf 34294120502) (leaf 18322292800)) (.fork (leaf 21543518272) (.fork (leaf 22080389184) (leaf 22348824640))))) (.fork (.fork (.fork (leaf 22483042368) (leaf 23691001920)) (.fork (leaf 26912227392) (.fork (leaf 27449098304) (leaf 28522840128)))) (.fork (.fork (leaf 29328146496) (leaf 30133452864)) (.fork (leaf 31072976960) (.fork (leaf 31475630144) (leaf 33354678336)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 19 1 (by decide)),(endpointC h 26 0 25 1 (by decide))⟩,⟨(endpointC h 26 0 31 1 (by decide)),⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 26 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 62 1 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩,⟨(endpointC h 31 0 31 0 (by decide)),⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 38 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩,⟨(endpointC h 31 0 7 1 (by decide)),⟨(endpointC h 31 0 11 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩,⟨(endpointC h 31 0 38 1 (by decide)),⟨(endpointC h 31 0 41 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891549248) (leaf 2236483)) (.fork (leaf 2236611) (.fork (leaf 2482243) (leaf 2482371)))) (.fork (.fork (leaf 2531395) (leaf 2629699)) (.fork (leaf 2629827) (.fork (leaf 2695235) (leaf 2695363))))) (.fork (.fork (.fork (leaf 2728003) (leaf 2728131)) (.fork (leaf 2744387) (.fork (leaf 2744515) (leaf 2891843)))) (.fork (.fork (leaf 2891971) (leaf 3285059)) (.fork (leaf 3285187) (.fork (leaf 3350723) (leaf 3481667)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 59 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩,⟨(endpointC h 32 1 7 0 (by decide)),⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 1 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 1 31 0 (by decide)),⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 1 37 0 (by decide))⟩,⟨(endpointC h 32 0 38 0 (by decide)),⟨(endpointC h 32 1 38 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 47 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩,⟨(endpointC h 32 1 7 1 (by decide)),⟨(endpointC h 32 1 11 1 (by decide)),(endpointC h 32 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3481795) (leaf 3580099)) (.fork (leaf 3678275) (.fork (leaf 3678403) (leaf 3776707)))) (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 4137027) (.fork (leaf 4137155) (leaf 21543616588))))) (.fork (.fork (.fork (leaf 22483140684) (leaf 23691100236)) (.fork (leaf 26912325708) (.fork (leaf 28522938444) (leaf 30133551180)))) (.fork (.fork (leaf 33354776652) (leaf 33891647564)) (.fork (leaf 18322407502) (.fork (leaf 21543632974) (leaf 22080503886)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩,⟨(endpointC h 32 0 31 1 (by decide)),⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩,⟨(endpointC h 32 0 59 1 (by decide)),⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 37 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 38 0 (by decide)),(endpointC h 37 0 47 0 (by decide))⟩,⟨(endpointC h 37 0 7 1 (by decide)),⟨(endpointC h 37 0 19 1 (by decide)),(endpointC h 37 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 55 1 (by decide)),(endpointC h 37 0 59 1 (by decide))⟩,⟨(endpointC h 38 0 7 0 (by decide)),⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23691116622) (leaf 25570164814)) (.fork (leaf 26912342094) (leaf 28522954830))) (.fork (.fork (leaf 33354793038) (leaf 33891663950)) (.fork (leaf 18322456660) (.fork (leaf 21543682132) (leaf 22080553044))))) (.fork (.fork (.fork (leaf 23691165780) (leaf 25570213972)) (.fork (leaf 33354842196) (.fork (leaf 18322473046) (leaf 21543698518)))) (.fork (.fork (leaf 22080569430) (leaf 23691182166)) (.fork (leaf 28523020374) (.fork (leaf 33354858582) (leaf 18322686064)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 47 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩,⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 38 0 59 1 (by decide))⟩,⟨(endpointC h 41 0 7 0 (by decide)),⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 47 0 (by decide)),(endpointC h 41 0 61 0 (by decide))⟩,⟨(endpointC h 41 0 55 1 (by decide)),⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 35 0 (by decide)),(endpointC h 42 0 47 0 (by decide))⟩,⟨(endpointC h 42 0 19 1 (by decide)),⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18859556976) (leaf 20335951984)) (.fork (leaf 20738605168) (.fork (leaf 20872822896) (leaf 21543911536)))) (.fork (.fork (leaf 22080782448) (leaf 22349217904)) (.fork (leaf 22886088816) (.fork (leaf 23691395184) (leaf 25570443376))))) (.fork (.fork (.fork (leaf 26107314288) (leaf 26912620656)) (.fork (leaf 27449491568) (.fork (leaf 28523233392) (leaf 28791668848)))) (.fork (.fork (leaf 29328539760) (leaf 30133846128)) (.fork (leaf 30939152496) (.fork (leaf 31073370224) (leaf 31476023408)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 11 0 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩,⟨(endpointC h 55 0 25 0 (by decide)),⟨(endpointC h 55 0 26 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 35 0 (by decide)),(endpointC h 55 0 37 0 (by decide))⟩,⟨(endpointC h 55 0 41 0 (by decide)),⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 1 1 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩,⟨(endpointC h 55 0 11 1 (by decide)),⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 21 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 25 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩,⟨(endpointC h 55 0 37 1 (by decide)),⟨(endpointC h 55 0 38 1 (by decide)),(endpointC h 55 0 41 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33355071600) (leaf 33891942512)) (.fork (leaf 46843117578) (.fork (leaf 8176315) (leaf 46977351692)))) (.fork (.fork (leaf 8471527) (leaf 69532967613)) (.fork (leaf 8766475) (.fork (leaf 8782861) (leaf 9061423))))) (.fork (.fork (.fork (leaf 9077809) (leaf 47380054034)) (.fork (leaf 76781609667) (.fork (leaf 76915843779) (leaf 9667705)))) (.fork (.fork (leaf 9684091) (leaf 9962653)) (.fork (leaf 9979039) (.fork (leaf 10257601) (leaf 10273987)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 55 1 (by decide)),(endpointC h 55 0 59 1 (by decide))⟩,⟨(missingC h 4 (by decide)),⟨(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 4 (by decide)),(missingC h 5 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 5 1 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 5 2 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 1 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 2 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 1 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 2 (by decide) (by decide)),(missingC h 8 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 2 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 3 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 2 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 3 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 2 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 3 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 2 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 3 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 10552549) (leaf 10568935)) (.fork (leaf 10847497) (.fork (leaf 10863883) (leaf 48185458718)))) (.fork (.fork (leaf 91413127887) (leaf 91547361999)) (.fork (leaf 11453779) (.fork (leaf 11470165) (leaf 48453926946))))) (.fork (.fork (.fork (leaf 96379790035) (leaf 96514024147)) (.fork (leaf 48588161060) (.fork (leaf 12076447) (leaf 98930238165)))) (.fork (.fork (leaf 48722395174) (leaf 12371395)) (.fork (leaf 101480686295) (.fork (leaf 48856629288) (leaf 103896900313)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 2 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 3 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 2 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 3 (by decide) (by decide)),(missingC h 14 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 14 3 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 14 4 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 3 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 4 (by decide) (by decide)),(missingC h 16 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 4 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 5 (by decide))⟩,⟨(missingC h 17 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 17 5 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 5 (by decide))⟩⟩⟩,⟨⟨(missingC h 18 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 5 (by decide) (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 18 6 (by decide)),⟨(missingC h 19 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 19 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 104031134425) (leaf 48990863402)) (.fork (leaf 12977677) (.fork (leaf 106581582555) (leaf 13272625)))) (.fork (.fork (leaf 13305397) (leaf 13567573)) (.fork (leaf 13600345) (.fork (leaf 49393565744) (leaf 113695990497))))) (.fork (.fork (.fork (leaf 13895293) (leaf 14173855)) (.fork (leaf 14190241) (.fork (leaf 14468803) (leaf 14485189)))) (.fork (.fork (leaf 14763751) (leaf 14780137)) (.fork (leaf 15058699) (.fork (leaf 15075085) (leaf 50064736314)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 19 7 (by decide)),(missingC h 20 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 20 6 (by decide) (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 8 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 6 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 8 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 6 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 8 (by decide) (by decide)),⟨(missingC h 23 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 8 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 7 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 8 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 7 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 8 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 7 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 8 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 7 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 8 (by decide) (by decide)),(missingC h 28 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 125911294699) (leaf 126045528811)) (.fork (leaf 50198970428) (.fork (leaf 128461742829) (leaf 128595976941)))) (.fork (.fork (leaf 15976315) (leaf 15992701)) (.fork (leaf 16271263) (.fork (leaf 16287649) (leaf 50601672770))))) (.fork (.fork (.fork (leaf 135844618995) (leaf 135978853107)) (.fork (leaf 16877545) (.fork (leaf 16893931) (leaf 50870140998)))) (.fork (.fork (leaf 140811281143) (leaf 140945515255)) (.fork (leaf 17483827) (.fork (leaf 17500213) (leaf 17778775)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 8 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 9 (by decide))⟩,⟨(missingC h 29 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 9 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 10 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 10 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 9 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 10 (by decide) (by decide)),(missingC h 32 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 10 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 11 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 10 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 11 (by decide) (by decide)),(missingC h 34 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 34 11 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 34 12 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 11 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 11 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 17795161) (leaf 18073723)) (.fork (leaf 18090109) (.fork (leaf 18368671) (leaf 18385057)))) (.fork (.fork (leaf 18663619) (leaf 18680005)) (.fork (leaf 51675545682) (.fork (leaf 18974953) (leaf 155442799363))))) (.fork (.fork (.fork (leaf 19269901) (leaf 19564849)) (.fork (leaf 19859797) (.fork (leaf 52212482138) (leaf 165241889547)))) (.fork (.fork (leaf 20466079) (leaf 20761027)) (.fork (leaf 21055975) (.fork (leaf 21350923) (leaf 52883652708)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 11 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 12 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 11 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 12 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 11 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 12 (by decide) (by decide))⟩,⟨(missingC h 40 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 12 (by decide) (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 40 12 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 12 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 12 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 12 (by decide) (by decide)),⟨(missingC h 44 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 13 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 13 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 13 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 13 (by decide) (by decide)),(missingC h 49 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 177457193749) (leaf 21957205)) (.fork (leaf 22252153) (.fork (leaf 53286355050) (leaf 184840069915)))) (.fork (.fork (leaf 53420589164) (leaf 187390518045)) (.fork (leaf 23169769) (.fork (leaf 23464717) (leaf 53823291506))))) (.fork (.fork (.fork (leaf 194773394211) (leaf 24070999)) (.fork (leaf 24365947) (.fork (leaf 24660895) (leaf 24955843)))) (.fork (.fork (leaf 25250791) (leaf 25545739)) (.fork (leaf 54762930304) (.fork (leaf 211821126449) (leaf 3157)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 49 14 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 14 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 14 (by decide) (by decide)),⟨(missingC h 52 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 15 (by decide))⟩⟩⟩,⟨⟨(missingC h 53 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 53 16 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 16 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 16 (by decide) (by decide)),(missingC h 56 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 17 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 17 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 58 17 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 59 17 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 60 17 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 61 17 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 62 17 (by decide) (by decide))⟩,⟨(missingC h 63 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 63 18 (by decide)),(Wedge.Glued.capC h.sh (counters (t:=t) (p:=p) (d:=d)))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 37934560485379) (.fork (leaf 643768717489364360317315907589) (leaf 4243717)))) (.fork (.fork (leaf 4342021) (leaf 8246941245443)) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267)))))) (.fork (.fork (.fork (.fork (leaf 648721082183211673325238550535) (leaf 4210951)) (.fork (leaf 40133315338247) (.fork (leaf 40133852209159) (leaf 40133315338245)))) (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 653673445696395303623195672580) (.fork (leaf 4227337) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293)))) (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 25839664226311) (leaf 43431850270727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 43433863536647) (leaf 668530540958600925356459376646)))) (.fork (.fork (leaf 61028197326863) (leaf 4342031)) (.fork (leaf 9346855575561) (.fork (leaf 18143082831885) (leaf 44531361898509))))) (.fork (.fork (.fork (leaf 79715733987341) (leaf 79716807745551)) (.fork (leaf 79716807745545) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673463561658670717739598970888) (leaf 4227345)))))) (.fork (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801)))) (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801122309))))) (.fork (.fork (.fork (leaf 683387635040142857783157604356) (leaf 683387635040034771392100712452)) (.fork (leaf 683387633859443150674689409028) (.fork (leaf 64327134912533) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (leaf 30238247673863)) (.fork (leaf 47832446984199) (.fork (leaf 18143619768341) (leaf 693273020434023940974270644232)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (leaf 4292891))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 51129505521691) (.fork (leaf 703197093815532109814848192524) (leaf 4243741))))) (.fork (.fork (.fork (leaf 4325661) (leaf 34636831121435)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))) (.fork (.fork (leaf 53328528793625) (leaf 53328528793617)) (.fork (leaf 53330676293663) (.fork (leaf 53328528777241) (leaf 53328528777233)))))) (.fork (.fork (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649)))) (.fork (.fork (leaf 70925010083873) (leaf 54428308889603)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078338053))))) (.fork (.fork (.fork (leaf 30239724199943) (leaf 56628540203047)) (.fork (leaf 56628540137479) (.fork (leaf 34638307647527) (leaf 32438747504683)))) (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111044505637))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621)))) (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))))) (.fork (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662)) (.fork (leaf 4210991) (.fork (leaf 4358447) (leaf 4374831)))))) (.fork (.fork (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 35737416605713) (.fork (leaf 32439284441139) (leaf 63225610018867)))) (.fork (.fork (leaf 31339772813363) (leaf 64325255864341)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141591779518863261732))))) (.fork (.fork (.fork (leaf 762625468075538427215415115796) (leaf 4227381)) (.fork (leaf 4358453) (.fork (leaf 34638307680279) (leaf 767577834835439090877182820374)))) (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276902)) (.fork (leaf 35738356228151) (.fork (leaf 35737953558581) (leaf 31339772813337))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 35737953542169)) (.fork (leaf 772530199529254877038446444568) (leaf 4325689))) (.fork (.fork (leaf 67624193450011) (leaf 35738222026797)) (.fork (leaf 33539064504365) (.fork (leaf 35738221977645) (leaf 68723839311917))))) (.fork (.fork (.fork (leaf 68723570810925) (leaf 35738356244535)) (.fork (leaf 35738356244527) (.fork (leaf 35738356211759) (leaf 35738356146207)))) (.fork (.fork (leaf 34638576148527) (leaf 34638307647519)) (.fork (leaf 787387293610796814962434359326) (.fork (leaf 4358463) (leaf 35738356228129)))))) (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4358465))))) (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 46734143692805) (leaf 46734412128261))))))) (.fork (.fork (.fork (.fork (.fork (leaf 802244386511814693860875452420) (leaf 44535388905541)) (.fork (leaf 48933972287557) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4342085) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 47833655336967))))) (.fork (.fork (.fork (leaf 807196751205662006868798095366) (leaf 44535523123271)) (.fork (leaf 48934106505287) (.fork (leaf 4391239) (leaf 48933166948361)))) (.fork (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)) (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)))))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771140) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4342089)))) (.fork (.fork (leaf 4391241) (leaf 50033081294923)) (.fork (leaf 58829174317131) (.fork (leaf 817101480593356630685620125706) (leaf 817101480593356629586108497930))))) (.fork (.fork (.fork (leaf 44535523156043) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 822053845287203943693542785036)))) (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4292941) (leaf 4309325))) (.fork (.fork (leaf 4342093) (leaf 4391245)) (.fork (leaf 52232104534087) (.fork (leaf 61029271330891) (leaf 52232104534031))))) (.fork (.fork (.fork (leaf 52232104501263) (leaf 827006209981051255601953816590)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)))) (.fork (.fork (leaf 53332689952847) (leaf 4211023)) (.fork (leaf 4292943) (.fork (leaf 4391247) (leaf 44535523156041)))))) (.fork (.fork (.fork (.fork (leaf 53331750412365) (leaf 44535523155985)) (.fork (leaf 53331750412361) (.fork (leaf 44535523123217) (leaf 53331750412305)))) (.fork (.fork (leaf 53331750395977) (leaf 44535388905489)) (.fork (leaf 53331750395921) (.fork (leaf 53331750363153) (leaf 836910939368709853920291733522))))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4211027)) (.fork (leaf 4276563) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507540)))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 4243797)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 53332690018391) (leaf 4211031))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332287348821) (leaf 48934106603593)) (.fork (leaf 53332287348809) (.fork (leaf 53332287332425) (leaf 53332287332377)))) (.fork (.fork (leaf 48933972287513) (leaf 53332287234073)) (.fork (leaf 52233044189211) (.fork (leaf 52232909840411) (leaf 67626341195803))))) (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 53332555817045) (.fork (leaf 53332555817037) (leaf 68725987057755)))) (.fork (.fork (leaf 68725718605901) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741)))))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 68725718556749)) (.fork (leaf 68725718491165) (.fork (leaf 70926889394269) (leaf 53332690034775)))) (.fork (.fork (leaf 53332690034767) (leaf 53332690001999)) (.fork (leaf 53332690001951) (.fork (leaf 53332689936415) (leaf 52232909938767))))) (.fork (.fork (.fork (leaf 866625127531762202371785605150) (leaf 4211039)) (.fork (leaf 53332555800609) (.fork (leaf 70925010313249) (leaf 70925010280481)))) (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4260193) (leaf 4292961))) (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4366867) (.fork (leaf 124801482793059) (leaf 124801751228515))))) (.fork (.fork (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4391267)))) (.fork (.fork (leaf 57731139264581) (leaf 57731273482279)) (.fork (leaf 891386950410734484999266664488) (.fork (leaf 4276585) (leaf 61030076801099)))))) (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 59930564993069)) (.fork (leaf 68726792429613) (.fork (leaf 68726792233005) (leaf 61029808201775)))) (.fork (.fork (leaf 4334095) (leaf 67627817787491)) (.fork (leaf 64329148555347) (.fork (leaf 67627683438675) (leaf 68727329415221))))) (.fork (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 921101138131064978430174593076) (.fork (leaf 4325749) (leaf 4301323)))) (.fork (.fork (leaf 137997233135739) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 70926889607285)))) (.fork (.fork (leaf 68727732084829) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4292989))))) (.fork (.fork (.fork (leaf 4358525) (leaf 4235779)) (.fork (leaf 70926889394241) (.fork (leaf 74225961426947) (leaf 80823165411331)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4571523) (leaf 4596271)) (.fork (leaf 81922811273347) (.fork (leaf 108311090339971) (leaf 90719709601923))))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221)))) (.fork (.fork (leaf 4571525) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 83022725570691)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (leaf 109412615250051))) (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 92919001325703) (.fork (leaf 84122371432581) (leaf 92918464454789))))) (.fork (.fork (.fork (leaf 92919001325701) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261243017) (leaf 970605443289473469417939566600)))) (.fork (.fork (leaf 88520954880137) (leaf 4456841)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003)))))) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113811198713999) (leaf 113811198697607))))) (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985452865374135659451705769998)) (.fork (leaf 114912857825423) (.fork (leaf 4456847) (leaf 4489615)))) (.fork (.fork (leaf 4571535) (leaf 114909770817673)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))))))) (.fork (.fork (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 4424081)))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (.fork (leaf 119311307055253) (leaf 134704470073493)))))) (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 118207768879239)) (.fork (leaf 1005271996146404660473263865878) (.fork (leaf 119311441272983) (leaf 4456855)))) (.fork (.fork (leaf 4522391) (leaf 4538775)) (.fork (leaf 119307817394313) (.fork (leaf 101715631349785) (leaf 1010224360840251973481186525208))))) (.fork (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)) (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)))) (.fork (.fork (leaf 1010224360840251973481320841352) (leaf 106115288539289)) (.fork (leaf 4424089) (.fork (leaf 4473241) (leaf 4538777))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4571545) (leaf 86322065858587)) (.fork (leaf 120407060602907) (leaf 120407194820635))) (.fork (.fork (leaf 120406926319643) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 121508719730843) (.fork (leaf 1020129090227928585098253926428) (leaf 4489629)))) (.fork (.fork (leaf 87421577519247) (leaf 105014032031887)) (.fork (leaf 88521357598865) (.fork (leaf 106113677910169) (leaf 88521223381137)))))) (.fork (.fork (.fork (.fork (leaf 106113677893785) (leaf 106113677893777)) (.fork (leaf 106113677861009) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 127004935774343) (.fork (leaf 1044890913106887354177939357734) (leaf 1044890913106860332580175134758)))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4473255) (.fork (leaf 4506023) (leaf 4555175))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4571559) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)))) (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 136904835539113) (.fork (leaf 4424105) (leaf 4456873))))) (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 102816082665643)))) (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021)))))) (.fork (.fork (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))) (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 105015105904807))))) (.fork (.fork (.fork (leaf 105015105872015) (leaf 131404458746023)) (.fork (leaf 105015105871919) (.fork (leaf 131403384938639) (leaf 131404458745999)))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371882249584611865968686)) (.fork (leaf 4407727) (.fork (leaf 97318524526761) (leaf 106114751783085)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766697) (leaf 97318390276241))) (.fork (.fork (leaf 132503030833321) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 132503030833297) (leaf 133603213615283))))) (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 1079557465668652625655670014100)) (.fork (leaf 4424117) (.fork (leaf 4571573) (leaf 106115288703145)))))) (.fork (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 101716973658265) (.fork (leaf 136901614280873) (leaf 136901614280857)))) (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 136901614182553) (leaf 105015911276699))))) (.fork (.fork (.fork (leaf 106115557187757) (leaf 103916399665325)) (.fork (leaf 106115557138605) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 103915996946589) (leaf 106115691405487)) (.fork (leaf 140200686117051) (.fork (leaf 106115691307167) (leaf 140200686117039))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200686117023) (leaf 140200551768223)) (.fork (leaf 141304358510783) (.fork (leaf 106115691389089) (leaf 1109271653573446052925511303232)))) (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4571585) (leaf 4596271)))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 125908377247941)))))) (.fork (.fork (.fork (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876)) (.fork (leaf 121510330736837) (.fork (leaf 4424133) (leaf 1124119076506712518494186946630)))) (.fork (.fork (leaf 4538823) (leaf 4587975)) (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682))))) (.fork (.fork (.fork (leaf 114912858317003) (leaf 4440523)) (.fork (leaf 4489675) (.fork (leaf 4538827) (leaf 4587979)))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 4424141))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4587981)) (.fork (leaf 131405532717199) (leaf 1143928535577245169356555534414))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)) (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 132507191877839) (leaf 4407759))))) (.fork (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 132505178595529) (.fork (leaf 132505178595473) (leaf 132505178579089)))) (.fork (.fork (leaf 132505178546321) (leaf 1148876064014398190837610709072)) (.fork (leaf 1148880900271092483464258715728) (.fork (leaf 4424145) (leaf 4538833)))))) (.fork (.fork (.fork (.fork (leaf 4587985) (leaf 120410953392339)) (.fork (leaf 1153833264669805403740172337234) (.fork (leaf 4407763) (leaf 1158785629363652716748094996564)))) (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660)) (.fork (leaf 136905641107669) (.fork (leaf 122609976631447) (leaf 1163737994057486516208356474966))))) (.fork (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568221270)) (.fork (leaf 136905775325399) (.fork (leaf 4407767) (leaf 136903762043093)))) (.fork (.fork (leaf 136903762043081) (leaf 136903762043033)) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 122610379350171))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510733439131) (leaf 121510733373595)) (.fork (leaf 138003676356763) (.fork (leaf 121510733455565) (leaf 121510330736797)))) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 1178595087991454503742496538716)) (.fork (leaf 4424157) (.fork (leaf 140202699612375) (leaf 140202699612367))))) (.fork (.fork (.fork (leaf 140202699579599) (leaf 140202699579551)) (.fork (leaf 4563499) (.fork (leaf 127008828317795) (leaf 127008828055651)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))))) (.fork (.fork (.fork (.fork (leaf 4588003) (leaf 128108474425541)) (.fork (leaf 128108608643239) (.fork (leaf 131407143526567) (leaf 127008828350631)))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404841)) (.fork (leaf 136904835915945) (.fork (leaf 136905372803301) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 141303956250857) (.fork (leaf 131407411962059) (leaf 132507057873069)))) (.fork (.fork (leaf 130307900154029) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 140203907735787)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058031) (leaf 140203907735759))) (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 140203773452463) (.fork (leaf 141304358904047) (leaf 132507057856721))))) (.fork (.fork (.fork (leaf 141303419347153) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))))) (.fork (.fork (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 135806129692899)))) (.fork (.fork (leaf 138005152948451) (leaf 135805995344051)) (.fork (leaf 133605898215603) (.fork (leaf 136905641320661) (leaf 136905641320629))))) (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641074869)) (.fork (leaf 1238016210652010589123188785268) (.fork (leaf 4424181) (leaf 140204444672243)))) (.fork (.fork (leaf 136905775538391) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 141304358969591) (leaf 136905775456441))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905641238745) (leaf 136905641107641)) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)))) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4588025) (leaf 140204713140347)))) (.fork (.fork (leaf 140204578857083) (leaf 140204578791547)) (.fork (leaf 140204578660475) (.fork (leaf 140204578398331) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578824383)) (.fork (leaf 140204310388927) (.fork (leaf 140204310257855) (leaf 140203773386943)))) (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 4432411)) (.fork (leaf 141304358969585) (.fork (leaf 141304358969537) (leaf 141304358904001))))) (.fork (.fork (.fork (leaf 141303956250817) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085)))) (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1318945))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1450033) (leaf 1515577))) (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279))))) (.fork (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1679437) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1892455)))))) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (.fork (leaf 2007157) (leaf 2023543)))) (.fork (.fork (leaf 2072701) (leaf 2089087)) (.fork (leaf 2105473) (.fork (leaf 84122370514961) (leaf 137998441078801))))) (.fork (.fork (.fork (leaf 99516070404121) (leaf 138000454344751)) (.fork (leaf 138003004481621) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 1204235) (leaf 1204363)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11678081070))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12886040640) (leaf 13691347020)) (.fork (leaf 13825564750) (.fork (leaf 14228217940) (leaf 16107044875)))) (.fork (.fork (leaf 16107266160) (leaf 9866182672)) (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 95667175669776))))) (.fork (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 105562780467216) (.fork (leaf 13087408144) (leaf 112159850332176)))) (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 131951059927056) (leaf 1204259)))))) (.fork (.fork (.fork (.fork (leaf 1335443) (leaf 11275493416)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526)))) (.fork (.fork (leaf 12886106176) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13691412556) (leaf 13825630286))))) (.fork (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16107331696) (.fork (leaf 11274616867) (leaf 11275624488)))) (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12215148598) (.fork (leaf 12886237248) (leaf 13691543628)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13825761358) (leaf 16107044899)) (.fork (leaf 16107462768) (leaf 95668786282536))) (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 105564391079976) (.fork (leaf 11274838056) (leaf 13087604776))))) (.fork (.fork (.fork (leaf 112161460944936) (leaf 113260972589096)) (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 131952670539816)))) (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 105564793733166) (.fork (leaf 11677491246) (leaf 13087653934)))))) (.fork (.fork (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 131953073193006)))) (.fork (.fork (leaf 12080144436) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 117659824472116) (leaf 131953475846196))))) (.fork (.fork (.fork (leaf 12214362166) (leaf 112162400469046)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846)))) (.fork (.fork (leaf 131953610063926) (leaf 12885450816)) (.fork (leaf 13087801408) (.fork (leaf 112163071557696) (leaf 113262583201856))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 131954281152576) (.fork (leaf 13691805772) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (leaf 14227767363)) (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 14362894422))))) (.fork (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 117661435084876)))) (.fork (.fork (leaf 131955086458956) (leaf 116562057658446)) (.fork (leaf 131955220676686) (.fork (leaf 117661971955796) (leaf 131955623329876)))))) (.fork (.fork (.fork (.fork (leaf 131955757547606) (leaf 2236427)) (.fork (leaf 2236555) (.fork (leaf 2482187) (leaf 2482315)))) (.fork (.fork (leaf 2531339) (leaf 2629643)) (.fork (leaf 2629771) (.fork (leaf 2695179) (leaf 2695307))))) (.fork (.fork (.fork (leaf 2727947) (leaf 2728075)) (.fork (leaf 2891787) (.fork (leaf 3285131) (leaf 3350667)))) (.fork (.fork (leaf 3481611) (leaf 3481739)) (.fork (leaf 3580043) (.fork (leaf 3678219) (leaf 3678347)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3776651) (leaf 3793035)) (.fork (leaf 4071435) (leaf 4071563))) (.fork (.fork (leaf 4137099) (leaf 21543125008)) (.fork (leaf 23690608656) (.fork (leaf 25569656848) (leaf 28522446864))))) (.fork (.fork (.fork (leaf 29327753232) (leaf 30133059600)) (.fork (leaf 33354285072) (.fork (leaf 33891155984) (leaf 2236563)))) (.fork (.fork (leaf 2482323) (leaf 2531475)) (.fork (leaf 2547859) (.fork (leaf 2629779) (leaf 2695315)))))) (.fork (.fork (.fork (.fork (leaf 2793619) (leaf 2891923)) (.fork (leaf 3121299) (.fork (leaf 3350675) (leaf 3481747)))) (.fork (.fork (leaf 3580051) (leaf 3678355)) (.fork (leaf 3776659) (.fork (leaf 3858579) (leaf 4071571))))) (.fork (.fork (.fork (leaf 4137107) (leaf 2236451)) (.fork (leaf 2236579) (.fork (leaf 2465827) (leaf 2482211)))) (.fork (.fork (leaf 2531363) (leaf 2629667)) (.fork (leaf 2629795) (.fork (leaf 2695203) (leaf 2695331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2727971) (leaf 2891811)) (.fork (leaf 3285155) (.fork (leaf 3350691) (leaf 3481635)))) (.fork (.fork (leaf 3481763) (leaf 3580067)) (.fork (leaf 3678243) (.fork (leaf 3678371) (leaf 3776675))))) (.fork (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 4137123) (.fork (leaf 17651007528) (leaf 18322096168)))) (.fork (.fork (leaf 19127402536) (leaf 20335362088)) (.fork (leaf 20738015272) (.fork (leaf 21543321640) (leaf 22080192552)))))) (.fork (.fork (.fork (.fork (leaf 22348628008) (leaf 22482845736)) (.fork (leaf 23690805288) (.fork (leaf 25569853480) (leaf 26106724392)))) (.fork (.fork (leaf 26912030760) (leaf 27448901672)) (.fork (leaf 28925296680) (.fork (leaf 29327949864) (leaf 30133256232))))) (.fork (.fork (.fork (leaf 30938562600) (leaf 31475433512)) (.fork (leaf 33354481704) (.fork (leaf 33891352616) (leaf 34294005800)))) (.fork (.fork (leaf 18322145326) (leaf 21543370798)) (.fork (leaf 22080241710) (.fork (leaf 22482894894) (leaf 23690854446)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25569902638) (leaf 26912079918)) (.fork (leaf 28522692654) (leaf 30133305390))) (.fork (.fork (leaf 33354530862) (leaf 33891401774)) (.fork (leaf 18322194484) (.fork (leaf 21543419956) (leaf 22080290868))))) (.fork (.fork (.fork (leaf 26912129076) (leaf 30133354548)) (.fork (leaf 33354580020) (.fork (leaf 33891450932) (leaf 18322210870)))) (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 23690919990) (.fork (leaf 25569968182) (leaf 26912145462)))))) (.fork (.fork (.fork (.fork (leaf 28522758198) (leaf 29328064566)) (.fork (leaf 30133370934) (.fork (leaf 33354596406) (leaf 33891467318)))) (.fork (.fork (leaf 34294120502) (leaf 18322292800)) (.fork (leaf 21543518272) (.fork (leaf 22080389184) (leaf 22348824640))))) (.fork (.fork (.fork (leaf 22483042368) (leaf 23691001920)) (.fork (leaf 26912227392) (.fork (leaf 27449098304) (leaf 28522840128)))) (.fork (.fork (leaf 29328146496) (leaf 30133452864)) (.fork (leaf 31072976960) (.fork (leaf 31475630144) (leaf 33354678336))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33891549248) (leaf 2236483)) (.fork (leaf 2236611) (.fork (leaf 2482243) (leaf 2482371)))) (.fork (.fork (leaf 2531395) (leaf 2629699)) (.fork (leaf 2629827) (.fork (leaf 2695235) (leaf 2695363))))) (.fork (.fork (.fork (leaf 2728003) (leaf 2728131)) (.fork (leaf 2744387) (.fork (leaf 2744515) (leaf 2891843)))) (.fork (.fork (leaf 2891971) (leaf 3285059)) (.fork (leaf 3285187) (.fork (leaf 3350723) (leaf 3481667)))))) (.fork (.fork (.fork (.fork (leaf 3481795) (leaf 3580099)) (.fork (leaf 3678275) (.fork (leaf 3678403) (leaf 3776707)))) (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 4137027) (.fork (leaf 4137155) (leaf 21543616588))))) (.fork (.fork (.fork (leaf 22483140684) (leaf 23691100236)) (.fork (leaf 26912325708) (.fork (leaf 28522938444) (leaf 30133551180)))) (.fork (.fork (leaf 33354776652) (leaf 33891647564)) (.fork (leaf 18322407502) (.fork (leaf 21543632974) (leaf 22080503886))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 23691116622) (leaf 25570164814)) (.fork (leaf 26912342094) (leaf 28522954830))) (.fork (.fork (leaf 33354793038) (leaf 33891663950)) (.fork (leaf 18322456660) (.fork (leaf 21543682132) (leaf 22080553044))))) (.fork (.fork (.fork (leaf 23691165780) (leaf 25570213972)) (.fork (leaf 33354842196) (.fork (leaf 18322473046) (leaf 21543698518)))) (.fork (.fork (leaf 22080569430) (leaf 23691182166)) (.fork (leaf 28523020374) (.fork (leaf 33354858582) (leaf 18322686064)))))) (.fork (.fork (.fork (.fork (leaf 18859556976) (leaf 20335951984)) (.fork (leaf 20738605168) (.fork (leaf 20872822896) (leaf 21543911536)))) (.fork (.fork (leaf 22080782448) (leaf 22349217904)) (.fork (leaf 22886088816) (.fork (leaf 23691395184) (leaf 25570443376))))) (.fork (.fork (.fork (leaf 26107314288) (leaf 26912620656)) (.fork (leaf 27449491568) (.fork (leaf 28523233392) (leaf 28791668848)))) (.fork (.fork (leaf 29328539760) (leaf 30133846128)) (.fork (leaf 30939152496) (.fork (leaf 31073370224) (leaf 31476023408))))))) (.fork (.fork (.fork (.fork (.fork (leaf 33355071600) (leaf 33891942512)) (.fork (leaf 46843117578) (.fork (leaf 8176315) (leaf 46977351692)))) (.fork (.fork (leaf 8471527) (leaf 69532967613)) (.fork (leaf 8766475) (.fork (leaf 8782861) (leaf 9061423))))) (.fork (.fork (.fork (leaf 9077809) (leaf 47380054034)) (.fork (leaf 76781609667) (.fork (leaf 76915843779) (leaf 9667705)))) (.fork (.fork (leaf 9684091) (leaf 9962653)) (.fork (leaf 9979039) (.fork (leaf 10257601) (leaf 10273987)))))) (.fork (.fork (.fork (.fork (leaf 10552549) (leaf 10568935)) (.fork (leaf 10847497) (.fork (leaf 10863883) (leaf 48185458718)))) (.fork (.fork (leaf 91413127887) (leaf 91547361999)) (.fork (leaf 11453779) (.fork (leaf 11470165) (leaf 48453926946))))) (.fork (.fork (.fork (leaf 96379790035) (leaf 96514024147)) (.fork (leaf 48588161060) (.fork (leaf 12076447) (leaf 98930238165)))) (.fork (.fork (leaf 48722395174) (leaf 12371395)) (.fork (leaf 101480686295) (.fork (leaf 48856629288) (leaf 103896900313)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 104031134425) (leaf 48990863402)) (.fork (leaf 12977677) (.fork (leaf 106581582555) (leaf 13272625)))) (.fork (.fork (leaf 13305397) (leaf 13567573)) (.fork (leaf 13600345) (.fork (leaf 49393565744) (leaf 113695990497))))) (.fork (.fork (.fork (leaf 13895293) (leaf 14173855)) (.fork (leaf 14190241) (.fork (leaf 14468803) (leaf 14485189)))) (.fork (.fork (leaf 14763751) (leaf 14780137)) (.fork (leaf 15058699) (.fork (leaf 15075085) (leaf 50064736314)))))) (.fork (.fork (.fork (.fork (leaf 125911294699) (leaf 126045528811)) (.fork (leaf 50198970428) (.fork (leaf 128461742829) (leaf 128595976941)))) (.fork (.fork (leaf 15976315) (leaf 15992701)) (.fork (leaf 16271263) (.fork (leaf 16287649) (leaf 50601672770))))) (.fork (.fork (.fork (leaf 135844618995) (leaf 135978853107)) (.fork (leaf 16877545) (.fork (leaf 16893931) (leaf 50870140998)))) (.fork (.fork (leaf 140811281143) (leaf 140945515255)) (.fork (leaf 17483827) (.fork (leaf 17500213) (leaf 17778775))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17795161) (leaf 18073723)) (.fork (leaf 18090109) (.fork (leaf 18368671) (leaf 18385057)))) (.fork (.fork (leaf 18663619) (leaf 18680005)) (.fork (leaf 51675545682) (.fork (leaf 18974953) (leaf 155442799363))))) (.fork (.fork (.fork (leaf 19269901) (leaf 19564849)) (.fork (leaf 19859797) (.fork (leaf 52212482138) (leaf 165241889547)))) (.fork (.fork (leaf 20466079) (leaf 20761027)) (.fork (leaf 21055975) (.fork (leaf 21350923) (leaf 52883652708)))))) (.fork (.fork (.fork (.fork (leaf 177457193749) (leaf 21957205)) (.fork (leaf 22252153) (.fork (leaf 53286355050) (leaf 184840069915)))) (.fork (.fork (leaf 53420589164) (leaf 187390518045)) (.fork (leaf 23169769) (.fork (leaf 23464717) (leaf 53823291506))))) (.fork (.fork (.fork (leaf 194773394211) (leaf 24070999)) (.fork (leaf 24365947) (.fork (leaf 24660895) (leaf 24955843)))) (.fork (.fork (leaf 25250791) (leaf 25545739)) (.fork (leaf 54762930304) (.fork (leaf 211821126449) (leaf 3157))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [31289353161211282100225,290172600616928087850389507,43893531317140859200334999466348549,62721974620447916003342,329669314667782341886561420658827857935,1862084285640941804983915515923,2416681423240792168138723168280,334986226650931677965469319433167835161,26611551472501694385986224773140509,43974660955555465882030788471492663,4714380351965818014967838675000,837276962873,204715715923834479875035254791665913916,2795589178279578608743152335584827031729545696354209435718,42512821916204311943080085215842375,180786690887057399296261342489443831885,225985959915699185630443369616426799186,1851276983629407728684592083897777163898963,180786690887057399296261375476134842488,4536095224758256227553485590649,32886730854116157514563312765433374896712696565895,4496476306026850073976747790640,25151990491887668129870123727786326,329669314529127012267222960764056244567,35569087906677317439875,24502874215652748996693369538679181,145239413134,22068687851214777970012097658524050,334986226591506927531424742891830645151,20771485298707993333381199440646587,1039013191181001508205453576474328517624670975799782584920744215368891889847878057408524816877,180781498580256658232740009300354929135,43567269502090665129625028923593201,180786691055414826934773596026428461554,180786691055414826935007800800579949044,3169205089899514502266808701429,281811994949073091083036218040371122678,34400878286054996355003299541553657,145237709306,110339658236,281815159004971260743622292214492959230,204715715834672574048607508248442573311]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 37433796331483772711041792663290758184805458879142703046357108214979511039550866357429370250494575319916577018624424648125366587116583547432798791791467794555214975800053523095343346924554953175817542861730386623756279018131249485810214289764288023089560095617439494838608096613070358608451848828012545367060635329874085304236505608681217901070507619199400084924742895984996200009570626700537706535239887049342808145951372674451010576562318914767560229899426394930117421182258667220630146618620661361291378662964376089979287991791903263420423179958415260359396036916726069618667408964315410979567629140610773752204076262968985173813857142993382320760293532856967419886208677222651181364808507204830957544282281547075495820816309875792323307105988832845312456310172435194906235034405889991417257498703838339280959389109864179940998055194763922218986000005822806301446795275755762645859660415597509922776098244647543670311867968881165146480360229519394290113846781872514675535005578746652910345140257691146210482811329257903016681426420917928060469058425259287478564881677059457751684227018234134411428921061752439182749117379290296873292397345590317650902811941499800153803308652356523857832484587727600991481317336793336314275222914194967532843077472130470313022000206146816691068636331006026302429945983731427146147631935725369590973387145776111603957852643034479583290698742896344293568312963013054709805950794062571868014383606579870889538045675339215839745948777567905181561015983773086811419562326483440300645450488694987536192311652455773618372373008671154589351140476637487945864378129894074762628891585575416310368728402582757452358122643385032890218910161418113394547159982938249644684148633790087772568375382191192955592949362181465818924110734907973372204684601813770303036921724766882183843026522690107915339661553113988345254463225252189000279070297266296383468040598778515212975664151875171646580086091171515984658775127192360533583676428594191088436530369767018048974447039662921512205582071529816271624083626244420214810417229046286935492875989010274563753549529792630162915219576186650230115798783390077271023520522225046341658581721336324429128617365052587557173254951202253132504659112740556508938802808435210999003443007966945278220027687514385539609535210352996016887286367914843725209326497838543281066902892263998436242607208229697020343236569716707526731527901674944086587905378486784587711569847691202976456288119808418449465064278554727592606615062858710099722782423881421188566573030368538345313026099528749199331766032721717935879875191666197437052535125235204502803726009322594801129393817825705732374065976944759396902327438803752553251082068858172381177394201998405665587837864032200678015122130336057919153035466488747111749100142347549812091644952562093820746873154145578844994153069777430548485858604516619620671484767787266318129476988548917087732673775969517762592408339669998864536652906327014118993005406274153254227318)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [24989711405599679413259709092336128,147387617793,3347527697054309484932488565254,139864216071,142013272584,3288099320137791868688260272651,3288099321908733349556975440396,1484759985806680735895459857299617038740705919328588302,2991094064391856910206391095824,3268289863133344097525284803089,212692057929625910616795628322530791955,233962301564951795799709967101868380693,2206991148294064896001969964121238533673771585601999573526,40648345780556591932503439260586525,3169281252668872079474821173791,25962752094399687139706233443357221,186099059659935641976475227023529480845,3169205088866370713557492830878,43162096766047774152942870219264697,271180036964453118732863071963556090554,2341300877964058310528334680080217579885261,43242750948432238402841872903017167,329669314608361220000863092695000158982,281816538773338266188432059822844941063,909406092319129681315919676203478241034055610135000827572270113636895816750676934122017592037402069799688,42862022388715050234037857871827581539566032066972083349952772306677533145439471244041,8550734043953544736025779884298558319763073225246546343462953217983914313720524872439404755166764881865184012,285803329829594543882776625237187826445,25962722349988821341376621411570449,265862395022569459364472591800288678674,334986226650931677965451236856615932691,265862475835286759219624245176182510357,2700651025758472944734267859712008238142231,32454242362093741088905258800255770,289791500535351403257753963260164870940,314022468434759510344411729476787112707950664542644063775027110808018649971269223045015515848946419628368892545569566,40242836246231324739646833957540639,314022468434725911438815020326789481621246460454059375199580385816193728950699781941296686921303673626579213859525411,34888101785837554388561591848637220,40891863459700451058728490971697958,289791500822561956476607493682885169959,149533594408,311059148824479106845913790120268010281,36348603640774365979220955191317291,2795589178279578608735842149644263346977369473755260228400,35374632025900666463176820036080434,329669314529129430118844100839923422004,2177964678688214697677821434996383518561077,1247607548387978117110093312355439103319613831380554616738845984033851758024455421838375008595793191998262,329669314529127012267078770800868201271,44542568424457712653901311507501881,329669314667782341886975683652945974075,220668399459952862018772237913366631229,1807715528375983369304425462184607456072511,220668399459952862018772224714126824257,2733473160643470340087429075778,204715715923870748239973569215937516356,4555904682500627811459051950917,30830976061325863755319076650914632,3268289863133308068728265839433,329668097554835392831448998308226798411,40242826342711010456606833787802445,1229689590450555683425633774110891549094640667402677420459646071226141423055014134275327988649620335072080,37322020676646714446683558369596242,1376997623410690678515672364753467167166164705389056853,3941850149484205748954369037142,4476666848432088471460024292183,1383005856507937219655295756560047774142849795557299034,24502874109260193320881697697502044,24502874146735860711267074377716573,947481752936152352895396046759267570051313334751111579062247444504703647286313855157337424497397838484320,314022468434732631493460824315678432295143354810250004387314659415025504276517309126451333903019737833230000235582305,220668398984582678007402633110841856868,220668398984575424452448907742681633637,28559851305147899529856113934078822,329669314667782341886543331485206188904,26936099741556029352577140663915372,82523071487762040083437911060614541893274716580336713671065342892192964892152582354207154301938151468430178489197,314022468434728152003976542049505680156361908922517332447249371460219839141865055229268823263927603424720766552347505,265862475865002157194043504385235358579,2572472061417274666503491770413584649158125083715582706103722204860335846928598877714215486023343927408227976133461775223,22068856212264766416218882123764600,1807715528375983369304425462182401990366074,1220730611481844466583404182848886337288254968752962924296214129717018145269622955742970262211408712274812,32453915510862602248077773164024702,34401264537855543892709526683784065,3571630134367111,6779657420542857,2515960458220428,297460470669,2599543206155150,326455038863,355448427408,355985363857,3074590211806098,3078988795188115,26556300031150363540,3241736380453781,3404483965784982,27925561444712289175,444579877784,3804755053810585,464984642458,484314354587,493442274204,34483602951998116765,4292997809607582,533175571359,4530521312433056,592238580642,592775517091,611568292772,612105229221,631434941350,650764653480,699624690602,798422176687,827416744880,42837340469862738669863241236419510,43486615319706200879726026239841208,1249847293130155921320650754636007547597735476877789266273745973134815549895635582783755886089064799114171,1227449845708377879215076509690591670122619905244666872900914097019909520883163438579112894691223533622205,1236408824677089096057306278812865447235106487233605471040514053423764688367884082360636404664309962085310,1249847293130155921320650932496276112903836360217013368249913988029547439594965048032921669623939604779967,45110475893359959425771834543510464,45434994447018386152554990564086721,52284005576271795138,50950777357238408131,37834773508040889284,38447258659316765637,42374876924675167174,49617549139278894023,138791064520,138792375241,138789753802,138791982027,138792113100,138792244173,138792637390,41944676733798531495709248820712399,41944914447302065171209562179834832,139867362257,139863430098,139863954387,139865527252,139865789397,139866051542,42269195287456958222492404841288663,145239020504,145238758361,145238889434,1211771632513133249741174235866343994869667503424800224180446158418431088085572846712280968703447478146011,1211771632513133249741174413726612560175768386764024326156614173313162977784902311961446752238322283811804,146310075357,1220730611481844466583404004988617771982154085413738822320046114822286255570293490493804478676533906609118,44218049870799285927118155486925791,2273827090666464,152889137202164522095586,45005300166602593251,48284320920245507044,140937827301,140939400166,140939727847,140940448744,42593713841115384949275560861864937,142011306986,142013207531,42918232394773811676058716882441196,143087670253,143086883822,143085048815,143084655600,143084983281,143086752754,143087014899,43242988661935772078342186262139892,144159773685,144158790646,147384931319,147384472568,147384996857,147383817210,148458673147,148457952252,148461097981,148458738686,1238648569419266900267863543233165326207127249391616018599246027629996590539734778056851498622706763535359]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2226700879094059278601186427472254363975531378952733916417326259273755923038584550807849486846900811646183405228235387515115255758280031704040796472322687617236766955259150885425721153040095918643952054750227418579781764101856862242975542789109403758535283983152804724695569249426569044105183246638573541251681000417644677168872004192121109964984422237862754045016159594775962749089461290494192186381287413245143328547272040413286985918637676487863080704616977873434346538184832946523752240235027017320670723018914512748587849043334737769167339626647134735557436259447358036745855816071809100438315313759519609488866465034221520517135501575142830192518013053602214232908687642322643599050367659493565014447698965397577863694345158806977932026114207246726663509720178315760829480663168603727378745331978111105093087413887386156743468446553951965799108226124710343008667110026343523595858376227781553788791315292823322424991050895770074218673672905682564252408983118151375525872013102137357755260893060875021239679743075594094753187205096052354087336280066377083789377287971451087304220426885948252720965687537269290108111538131161886870099854972408884575447060256816753723548892260315214193784188870006573441631877292251206016725242215160301206932340627726793806474492681701925339452448860152341289995861390682672569895801772902819504320520024989404247999174308224036397493920463866072122274092580267145229383340489511699126468541891760219322127641965947804865768853390790669304098663309318027171827136515404179227969510817120202929005374499225820441574654057590557099565689606152321094998004191611296424058378215072947282883297945872258832073751819735244081197531575818192233450819460871982021146931682270523828402371826177407855344336385251046678049176205548493441833775158539971520649718104034830462660266579518754577916606820181737735204630718315369369652356317174394694013903404563974863065852868268819925739299098029608568606921116986618092941103465669585462902098470780655526718758293723182219923655347554246278430661796878303725313245847727005648043092272090294966592544297607939267398173632562209722086435758845275236934351576145089780844290881107715225315441757450374599634514604151876027353715134233614929940306056274317208620322451891866431731437830521041072709973286371209451198639852813408199605357969426060767201408775545641328351725619443200447266882594640661815735423535800878547109044067052370587017839716055892716609848281982897471701879528969944978941071463645359325441792802977273834500908656507392309934576098160659405815347157890857299171887465983062498859406380299627753583336344869445188435144033668623477960572123270636266684534313636901949187205071964357719495150138939945856133642993985853709897222858335600848491859420102467238968165157542728036618209752154332746979286909532780061081778766164533069352393195086854240846969897142741763654298352320173584463887061242309396773441712605735528239950979136836140444187635200203055466439088958338786986950264478876207048809744041923605182554624744996206024861795503618988191712691157256977945344530870068081081877742761152690179438246880832649543987350831782955733845840009320956464193622310663263086552413784213733555279492279567813390376291266850177111535897282165096948433082389208330102130453494374556648828488911254413200494215716044786347631589070787161230346423892127904662225407043865837272941391364718460642068148960921292337385536976979690770812048044379679307002717701324106581999103390083283998626494600997704773490922281368705135014915045758611881871848817122175341662868289524276157999004992623237316831666632390606971290469147945296501449737797347044644669980581680602865835833506136056538480491908420145243573198161558279653224595902713204942253311704329466422390822985951902209485309665)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [149533463552,149531956225,149531694082,149531890691,149533791236,150606156805,150607008774,150605698055,150606615560,150605435913,150606222346,150605370380,1256566527356689333952323081477712880432100413369493214878445940437706925509176065619898518568879620461581,1256566527356689333952323259337981445738201296708717316854613955332438815208505530869064302103754426127374,569000617539732829453001720455564397960220319789546765644693612534418770225165887130932239,587903392945117993853382747140803119271509264085661286980074138472556352327801692445840400,36501545289544438803,37114030440820315156,42269848960903835281478738002482197,43243404621879115461828206064210966,41945350216704183943947613135672343,111666023710775275260071113864121652248,42837994143311386508185462827783193,42270086674409139736314939791774746,111667808780722022333015724340992676891,8762595218031459531729811590747164,43811946032154885476094455557788701,44217594224227918884573400583509022,44542112777886345611356556604085279,45515668438861625791706024665814048,130277974990531682693623483478663369761,159523262527675440884594720916302337058,44461220852975272587126889360790563,159526507950930367488157768059916391460,25187042864483210277,25223076059548685350,26556304278045135911,1782163117026353967805830184,27889532497078522921,1874052695009528991695705130,29258793910103512107,33835088852551537709,35168237905673851951,2314155410628328609527174192,25963197756440607443559670334100529,111011485878800009926259726099057402469977491471557718209505629106066383880697867934816600589428954162,26936753373896771997326899487872051,37159692081219635016118158491751476,1043790776849797941409396958532538857392933526703294282718266502737203185352758102666657938849495253095477,26936753373896771997313700248065078,4555910727129671834804542805047,32291636424574613711617968346076216,3169281252668908119266956416057,3169281252668872081673844429882,2733434475017242671953838478395,4437086614293784211702045217852,4437010451524426632295009489981,4437086614293820249297304687678,3763492480381300689683561190463,2614577723545570838075144279104,2674044787859293618926168249409,3307908778618033211142551573573,3466384448673483194015612343366,4952064842608042356492755145799,3248480404358026903089242707016,3248480404358026903088705836105,3347527697054273456135469601866,3684254645279851767947855533131,4714380351965818014969986159692,3882421773157893877671758271565,5051104882929962842485103203406,3565412400770423373424913290319,3288099321908733349558586053713,3288099321908679299764377228370,4555904681762703998716461061203,4555904683533645479585176228948,215350837716757361802056450171237143637,4575714142308998702820921644118,4595504256057592763350442841178,3090043417567351111140193866843,2733473164185245202239662986332,4437086614293820240499064181853,4437086614293820249297305211998,4437086614293820249295157204063,3169281252668908119269104424032,3307908780684086572792722691170,4595523601084369933857034867811,3248480404358026903089244673126,3248461060364195340917863093351,3248480403177309174984658392168,3248480404357900795702069695593,281816538773338265745710202053815702635,329669314667782337311174340452933964908,4437085405367964597072870511725,220668399459958907385740074008964404334,26936277996459205673996728802874479,220665883688486002845391156707193164912,26936278003712760627722096963097713,329669314667782341886975677055876207730,38332820853848651367672917730652548836355644719504672293024860809297699387872603183705391656649054700521927054451,314022468434725911438414522755564532367935190883249842053676928874788923923086413886971670245680664667897996148577396,168823957093254055133703095283208956804547094123637,26611551472501989515868194491077751,26936753373896771997313703469290617,911645837061307485526476970270172461601367006795357186503847618889282977347431280031243384605052124632186,2308633109533045621389528261846635585475707,34238985495089327314007140776121469,2308629782974481707271758689476028361086078,30830976061325863755319075576910976,44708187054823611381212001304789951481907404602665331624990375858375546860823135705782226739273002550834422669686616476456069,149835186243698471583871611681378818699118539047295597737008965585959617720325481954546983566676432007,372203474579307724337596985681841820809,18912333322331181515754800965945748105815397515,2874788520043643710325391624171279861748876,329669314529127012119036443856387708049,2700651025758472939899007879572004011414675,3961659608259324773984574411924,38332820853849198180354104530722457464561401879916425246409589352695256492707176959727333287506775685029383214230,41378641290188386404907991969535130,26773880095735248403402004212552859,40891863459700451058658105046635676,40891863459698679306395162180883613,30830530399283615249887734573470878,4679299420635788313123299169145683688337769492780195864269400959977029526592578085089580337902504410865570977,38332820853849198180354104530722464879778241553985596238685871510623230502504554336725016345583464066778786796706,233962301564917944105729211220783797412,233962301564917945138872997732151694502,281815159004980933183323050757386933416,26936109651121710621469840138179754,26611383109028836191610010159289516,10293792992105999023737430683465423917272856540270788980928777143306159469963084235707781274174030254537020590,2945653665003042088581688901435088437089455,227315350190570389196951895310476743856,28559851265248772599960081387230388,41378651200962698327480341269288117,22068687921332918247471179847046326,204715715834672574343773432228915319991,1916619174419807806578237947275339799303352,204715715923870747649659740058528388283,233962301564917945138945061923259389116,233962301564917944991317059540984763581,34238985495089327422093531833013439,10147009080682634446994338146166090353061876380964018989009571457585396405893421207991300086774982210597524673,285803329859305104825625751834766808258,233962301564951795799655930503409702084,281815159004974888111430989679873496261,3027317444893302139413638432028284020659398,334985658634516796935778865867843704007,233962301564917945138891016524679582925,265862476172013705378482625205320029391,751327671079381300143742187551609514912241527158019280,36348613619248819002193903611188435,36348613619248819020208301852234964,36348613619248819020188510105638101,7405832655303098032860191661279645585153106096633852204248,3666789717468756055520180534594975302442822852179804280407148453795037,5268825141150053860269454464222,11240909647793338245559957897831933917141210335,221990000517053216349023387114980021474,4575714142308980684023291909348,41378651200962255605622576806565093,2373973971095984761285114265297955621311718,168821191800840131848027118312841203506587338118377,36348603708474949747400941826479338,233962301564917944548577176378059789547,297767842154857183824535649307485181164,25962752021863252519134941309998318,2700651025271695116664775025046064295482610,34401432955729326045929113350575348,297767842768954025997386648549674226937,233962301257902770176578692055997322490,107672989922924603427946649144337168615704443799778809363174653,180786690877146625427060645501893612798,3049099504547007381474554782094345973372159,70713415545545460784008519118240854196401973908633625456547077,27098388734991847698855393933858055,40242836246231619401088478442165515,36348613611995263976402144514282765,3248480403915305045320213468431,233962301564917945138872986736766784784,348928272010818129802198241841128772882,30830530399283615249898732911465747,30830530399283615051696364278158612,334986226591506929154738201590283113749,3049094187148236516265884678856758157972758,26611393006504373730557868005102871,862311080207371770828475226045567417779263266879826537581291836698,3248480404358008888690196354332,265862476172014912385984982352971142430,397739251164516792961963297,1229689590450555683425633774110891549189011999671708230152279381087904892810426499392584524023517992293667,2814859607507293618933214021940750292456743,271182714529760371142857923549102609705,2991152096374000095274051376426,271182714529760371142984030935738750252,311059148814575586827084950650304992558,11683460271360928952060639893886257,10073617124970952158622791877516430808403715851206378606510983210788831501751282374609583085733429528137667893,233962301535207383458027994200604153142,52093929536524157818170,138253991962742876746046859520825103676,1229689590450555683425633774110891549094640667402849071934671340839697892494395724556579138227274206254398,2337505251030925999026462627139,233962301257902770029004739477327877445,265862476172049973448723401007897777479,271182714559505990934475874395163989322,31817071596525851979,289791500574969112473386983034631886158,289791500535351403996074101564446774608,26611551483382321910427464744834385,16588313339014498360107046000977344014316081935098337974872581171330952629018216791566125109450068,233962301564917944400877120798183134549,36348603640774365979214356245157207,329669314608361218967827416766899295577,180786690877151461277913056608269047131,269408099157023010857464874322448136472502234062624093,362234832558000212017263669949102101855,36348613544294975266037752501409120,3307889435804919377075757356386,36347989618887069809970807240136036,4437085413632196007489959269733,334986226591504509679803576414528869734,45369243023613859980163917706548331532682498026526866574751050171561722723847516967595720614968740163159402992509788381877610,676054403537718355360056115211256514817493572068208665799372539671192455570318681811790633794970770595697977813210479,200727545634048443732645679314963469682,2177932774376709174826369230320620253517176,99641144941283182781436525159094406675743982291108230281303424,19914371984280752450276400072592597764486571597561891083544396689228626163215282312582,904032306555553959089378854991524403604803207920096651,2700651025758472939898859693068292361459085,1851276984359812158903595012172658842047886,281816538773349146078086733716388058511,2700646372324623240917706738804126041773458,36348613544293647100473243922863508,163707095801495743951940147488657074507309240292760,289786957275600183955413390601866614170,4437078158896686718790319642015,30830530399283615249872344632399264,26936109645077081469344695127152033,1236408824677089096057306278819198268948382854841788379936054673757172353527429037127077722668455031838117,27098388727737259745465289083917735,181246185890695916327758966363132915085447773197738,289791500624483086086589599843102627244,329669314667782341886993698053066069422,329669314667782341886993695853505942959,200728924847881181770702995869718222256,22124778546456907211651537655579851583191946678,334986226650931677965451300636611843512,329669314529129430709572300759698511289,329669314667782341887047811617607128506,1068427969013753780265498107770232126375983074941006755923014870851480298029372011457070592668939428402619,3288119872614595078127415236032,35038538817944593110871403668097651357582225738052584417107058955842319408502095923578086421218569953328973581745418223588804,2700650360008570947728389912633887377757639,2700651025758472939898860269590617316038088,4277165383049877099928690016785172832459340942951258317737217155249382057823264274765551907375317750135384460538652235211,329669314667782337606862684192157210060,4437086614293820233901189404109,354245183993957794326849152608494523855,180789044280397931634582743388680099281,41378651200962255605622568215614930,329669314529122172874523561740882941395,27098200556015585089220392424805845,180786690887050145888953636101090940375,4555904683533627465186666747353,1256566527356689333952323081477712880526471745638524024571079250299470395264588430737155053942777277683163,84329853010420689094847961819234986830230337346203361130775289304460135454222028461060202397070704686289882551773,1341088528850547207576482719799430839476078809672062432,348267877318712142683245419468543038946,1377018815095212671564847581162046186099149934054970851,329669314529091949433362871076364228068,5659280636816312607249974313338852426938283240071231844337559905643849095485083953789156779030993183845290839474387916263,2308629782568744379888528690664498496017897,334986226650931677965451300632585311725,38332820853849198213741139103270344247451116762343613113603154337742467839935309016407994738068052714671516521966,281816538684202956582497904731738084847,265862476172014913714006429475520648689,212686865157322237048653658938628543986,212686864563100137711684613937781183987,34401432877147376757435356195067381,354245183993957793293813470082250151415,346274602856122751956330644648507905528,233962301564917944991317048532981880315,233962301257901561250849151631009781245,2703702151933648721566110946814,220660610242190476886619678899851105791]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1695537386511910775541144775304339458919464359960042786348959977215737508637597064429545604489834689845158642959159445154525021907388446467355588015365386622755247553545493534191404258362299745346803342483109328258396409552208694299109290060483309652569089946927391748181731158896889222610033773369061048645089516660312553578479207793738923641905747171850903265242791789089820304948638474520918642851116397127828897087348115836866773495396444060815843575737794997946911612993237603577907986424847935686924183477014930658231711680680492140168068128411986737459525633914590154228125940154419059108586531978339962679493195027592606666305045015979974835804429150443986963117271188135023677500296593974404903778960434403007616053358866133287824070102821844223447443865489238851918831214301256422664350261810965453237303251558160719608208131087709116985090443554216938415597586092580157288567755446454129416902512392565581666656082036123788363715552424432954391412642033471510610559753732432134467061887861140883917774082279096135978453102216829087616658510513501519639507646143682967167145439655405079225549413269645375032383614285452868062766742766676031109738218062221419796368529700556021438289097636674489270484193604234249145423308594728179114237365018761380684013077533616004073005797014962899686568550815242005385862131967918011177122114148005531367115237935120389805151143107527459758912359014631378319233061237215985403967392700986740146799593244281388098615954572316572405183982444939840177929147197107045982524209661938524936402528855550618590583463271547521339197703757242668767100019598281019910424286726480739576068156486081587497923609065988645493541395901151161167134713223185114477171753570956036384702705705163649020391297526076914693619772151536342807439649638932422134829569246470614577667518638659909599657262193937175471442306410694807749675367471988736021394303415581197670955273344390333048707502468911550747441261389667536640001221728918851486195043211277509354456310315783844945530801903529392041439100568508903189040657615639801376826917066606075542067578917892299131742056191893773886989630584251190737056350581263207653860809931101677898914156991917521084621172571438152292597689468340955631554892645413107356997211363932750780251846337451956923449641602418375382387421958513209264986018563580854540930678859939993069437582243095613241036204250430850380662864710815354066055343653459205310803246555356695220885750520197120116207551572172557952827883878572484372129785682003310117445060409321089969082872904562797554113590420830169083631940994905335257463434341629721607585201120974996219143446862692581742531039134235374909205197872485838983484755672282802955942837253695978986770016972354652259858766605170915626924010599084608301986319815212827655527594376061343574542373777339171991255435757378074943619752692332776519458966834010752641273542641031215029107202099382035194053103538174779179587595046812587844759637469964175601752227375269810362508483613398605284716148283944896098577157001330321234586234737194001652128733630799588930928362958521623951045892825580775067854502498764512141738911347683261655509208453155692872990772438633608117068809701415650508893632481054541601431161195484958881695935080803302377405700628608104570607127185101312267169664529465141685687651427282551021896705370334907915609126085999091525390387190088661815122549417436325321276896642262929675259253760709986615068635450862824775723416197853655628940324919345241037952272558848146556436972199775725664693246855028989441337683434710794289650660943136167440358563766017506014727947647099743592989076941361777425146529763695077720459563762832266559023904109050762581610870093447090002377099289292036548428807909901158936070705627086505210356885902381028736417590066000117676346001519613678019715513402393666026060227950571048683218685760846157673952056539341153842077901840730602939513122033316774623019336694898555662203932862193619798596826871607376020770479954462884301175851996315467334625141696782620664498035144694978257635891356025946541493962133202465129727894501515435802057415042535699091340526330)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [334986226650931677965757552016664303109,25962752021862366931282220647486985,25152079700950013273931205525050890,2308629782568754283408842757536114598483467,1137511577891686624730932940520992638815472457087587852,1484768762309598666152902183735459308652965177974855185,880289410670818226578672778342214241707663969834072093015247771475789891150909026795911099699249625011730,180786690887019922300471196623978010131,36348603698803543262561294213355028,233962301564951795799655915099240568341,19983809010063978008470333803460376989959362084,334986226591506927531406708697816897061,22124778550444591446594294754788921208657581606,22124778550444591446594293426587290517248579113,38332820853848377861167177872931467936805473252602235625108527259397334311737946416774480693385237407991286830636,36348613544294975410161736666748539,4437086614293820249295156975230,28559851261621995177147189905331840,26286993318060046896767398479763073,289791500822568000662839593871653607043,38332820853848377861134585297310123580070213730865459235067984481785757314829884507686971465537190511218016753287,334986226650931673685770576366206195336,180786690877146625427060645504041391753,334986226650931676194563869560494888587,329669314529122176121204561909292471948,2700651024622628290324645054591385770301069,40891873363221060489669272447751823,281815158975264327168581900466495166109,10397371725858294770925013458638781498263154702796112664245,24503517952944069847036332861757110,271180036964461581656105927390750480058,281811021314183953288591506789509633723,3169243775968373949579543353023,34401264523347253393620483181909697,119857585710319015125355296985217002404918193133250,334986226650931677817895292068379236036,1644360053833817841928238240636792016901871,314022468434759512258489745392120301412096413843552178191366708662278498714138227343897155213550065597822406309811952,25962722349988821341376621411342065,265865153450081387399248813215248291572,40242766921589419978316412020594422,181244044981035924937849545678570439377933604230907,265862394705648344612942549387177367295,2943916169519694873247561717574021342166095617,2572472061417549908741420887873840027303531843934113300850408926861811955741761785690520799844441008592684305431639725826,265862475835275876673440246468148991749,33103002145452433817909320525551367,372204529363633854591404245344308795144,28559851227771334232054041977853705,5620277838513471104152997434859958932336875279,28559851265248772599962280142051089,351586728002387962581041538487933835027,334986226591506929155026502343768938260,180786691055414826935007816193742739227,271180037271470711399096540311254210334,10128661091754713874901453036086876742353665159220736896512318531852066698520176257521243527547520075746613024,2177924133907869592566920800272141586536225,1220730611481844466583404182855219711141239078601912550310354809998735698804659057563959122103246163908389,8440646110386021279024028765236107317106660583666629638328208560332211262929929874506356869818526087436670763,271182714549567408672370972777689913133,27422946905149826026989546490664752,37159692092101738334143883918808881,127415866314672600269701777164616559740348330896398227870882141447412498211995719864888713170185721650,1426203646406363384273394833203,21905774902143333542426947486848820,36835133924360283479665662222243637,36672854840491326993900825301063478,26936753379942138965160789619939130,4437086614293658086721343985469,36672854840491326993900826643240766,5159836853209985630387390551871,32453915507237153225034192329905984,5159845313771883211573554452289,5229169955971864506967905408834,5427395123654208079483262867267,5397655544949697129464526444356,5348137943378281918468561475397,5120204632899912386988392814407,28559851265248772473837299709253451,36348603708474949819458535864702797,28559851265248772599960081120139086,28559851261621995051026607250609999,3248480405686318590380841637712,28559851265248772509870494774728529,36348613544294975211994556972963667,25962752094399687139728229582411604,13630690450064289276280745505462102,15903073118961387047561460385584983,19473054507772880967357754018109272,13630472548438563328977626747606873,19983776342956023431629691417193557049031792474,4679299420635888449750256900722957138644804865676573349784798721961161459787049119434245622255704843596437339,180786690887050145741343654714395563868,265862476172011286936547585587996530525,180786690877146625427060645501893744478,163707095806951563424863613256323665909027014186848,10293792992105999080775931811881286620944145427172929012330659935670683979319886289198299398177870383753041761,5457542365090772873683105628026117124256274975006448757397664643414111001476519872789618654009667248480643923819949561700,690804753951394563435259957055926554554402637817935867044953730832444546074777053215633896844865220293357394567731046,32887310717063413337113088666322112093838343509863,5659072544369824252462105104294575677351848247984752045653950248269580320509232412144829493716812776246720502275330119528,447606166683197760683615782468577704922341420401486074406953391981,48552154674371923908463,1780496275981279926496790994407561150341966451233973044071400271481954232470872118150914217840,1731607412549252260426348297885736074476731209785990574056132900697449081276552037202512680817,330041766593454182076880754,27422946905149825990960749471700851,26773830569670458164952863059580789,8762981469831269181649889574098806,69726994941171829597999132284306923280826738709322846127602110873907207286784214608504436948799166328,3169281252668782003083959244665,82526172306850385175788100001374078860786733046622265449241585082253786357117545191924349424846913834812618938234,5538237673780988767109853235662638125941057641742719660523544427309634606393919913864208248793655014607802217966373803899,105262583033126436868710354741890553928132723007791325388052350,1604372926958157698836743419768482128931013011853154175,2430953611362396539340380868236401094297677196968004233141626540062892783187367808,42269383506331905562609613042521985,5538381737366144334424472997391577395417053103829069631463002434253765513084773196798093054710665978685827597177687480194,2221506863867792269269239825649769678378883,26773880087272767395863820668868489,36348603708474949585266953704740746,388070205934956382462777229,25962445012733657300747364502116238,33103021952493062383989320865027984,18912295178802991661124481983361026038852491153,448741171313190128772288342980174793224581436925944474163519191849904140195733,281815159450642974103518793608595773336,5659424725803378146286223642752208897105851399883450555553392875153945339531980285788738901640743554860648694601041942425,200727545010089186199406317931283912602,43242770778445114142980012639426459,271180036964461581656322210144965105565,2703749302401941072917420939168,10397712945570617615945725303490012755056937134997428770721,23059569502703561583224357057891538744301950883,312388539099347892855930945555833493412,8511596062154764355233552470452228799055173138694109316223516555299880050743975073581172579735461,366248146241177443937599064192162837867945941803734034920810885638002864108308236491961671085267339273600511190197415517511325608,218001829732062149387475325835924346793,1039013191181001508204238747767911080067097945778057960541202976202042759897554956542881666990,8511596062154764355237169868961479443671953706496828609975588732369487322272987806013345880971183,65887010150625506511631089732596156705984235308453672570165170,433471976011849621644001362880160137743821557027068808451010487989181641919048656772143360602819516668338589193574324,8511596062155614295119551967135860820410337024274732621862592463203573991996797062490531035191221,8511596062154764355244408641385876484672040087142534689537675453708076941727791059824646788585398,1039013191181105269681299391136698556282380098334738593563275798602225830884632645133966350263,8511596062155614295119551966798846673914278472601736884109808476906907877299835674551973230778296,8440646110386021279024028765325041069395102420948592634704803155809203233183673029590099643910853741928093625,8511596062154764355242598727706988379984396893981574766603297997801275045661437940308141376903098,8511596062155250044702259422025260430670465136978215547541416447260577878872520107774072676521915,4714380351965818014954951186364,4595504256057592754539315238845,4595523601084369933855957096382,290172598959570435334117311,1039013191181001508204238747767911079968994285919815044092856917292123748564961609924347008960,1039013191181001508204238747771202491112410851840770558266709181977898437682769169607288788929,1039013191181075625097203243857604568616921233469579596239857884217197916626601869249135876034,8511596062154885794284967760311232483455607401535781829592478714385893059135181641379611353913283,1110983392654980006973685586352765110982092515105869813614230046367690197271436103152410229742027780757444,7339766774710786973821194498643262173596884406380817026548282476068274307903680688772254899632479565227595717,1030352308396731115648729068434817095556756118070725285071053220817844239652289094190275042643411975903175,8440646110386021279024028765273166214079352414690726957014647535869532723488772518228779755570910985334134728,11081471762030902053932379339502319505581253480775254981450243448072817763072464698459856067205065,4640472813097689656880339300804651301585175373133303407898922915223530344519036075274156922219193560885694353090505971658,4660720519031861869884728873389926663229218774151774099506468846287952460002374925633800544975066135892540281710335596491,52914059571758987017090010117207048064431342410530859803893101018501970515586441487557765022484485209800900188108,1110983392654980006973685667873114449212098548223975600128932300875743171650953441628881231338197540247501,895967623866062856052574970645211818105752884693315514289296006185137259483235069998332283682280286820302,1110983392654980006973685586352767871774995984795743653801314629332383143845926889785934728881162520991695,69726994941176305689437319875615362464444181804849254442267691946476001156020218450299321034412758992,576292673443123111505450083951837087315867147262142701653900515252204654282501012325348051695524425970996419064076241,1110983392654980006973685623408952182419693652068775908465771422972853046341642965174130360238113562925010,8440646110386021279024028765325040164769405254415815888056482775434923129511917829273193085648478680106768339,9101175952629596217128432626966136278382130402687541573820509269534020761813811531747034148337881813100894164,8477342088241862431357945805002639288539165403991536157527168322033449648942495156001147417318311871276750805,1110983392654980006973685586352767871774994339291186332595272474363200586495421907050069095301299172382678,566472684232656325912275957490142181373033988024790243647374502887773251752843990752415283622385263042446289700755415,2069082299643335183399969983785124686075864,1113222863857309871439354432787802934528200541745044318353399339209955491637128842348891295263367842863065,315254382392009685904182827268237245056238168849316469481105704120722980995939711391484491132800545645687941219063770,60127369418430766889543225332885625969947496851626956261606336035732765263690374542117468361902901016289123342299,329669314667792014031492556575431202781,2700651025758552178941706838402279394416606,12176773166748799625150492976980727700895406049,281815159004974887521045105129060308963,1481004571746467187767210688394810408146916,281811021304280432974074240026029594597,82523071487762040083437920509756033674697016024207748839461295189259906964004266674133216948911100779514235557862,9101173711791161894740791744853802419074831053132321537291210006263118886329251447594996451435220837236578279,3288119873500074831258585700329,84326752191332344002457041608090303805413854880602302390351290416750790715055050949339028778510660354430109587435,26936278024267008336379222115620844,9809162813379557668365207738423880430771185112591521814509,36348603640773775629360802011060206,271179955834848555524960163888471218159,743664981397972169734668710291070987384622621068821544652654458536808893801852818805670772429214378465265,350924061353539424318362089001740212211,36348603698803543262541502466758644,877108569188086326858592593098039994441630826592665193215326001142,69446386386877337037684292034581709989086395039890172984174430664161588405734198883782078709566408864672973428727,1110983119115132067229100554791721167330297090782092197843001155520916412549379737669685982389691624822777,850780496270947030184113091622970377538553910440664842034571483131,9101175952629596217128432626966136275621350979191185275300219518458599578682573859532611894124983230165784573,4437085405367838472092169279487]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 34174675249237244915879807242148836058737168094489411872837060580895613634560535311586504693333824545057231509684864016523439757100040812521536893718662097096087897110886658189881541024119869444916101218353691109346551206610559318726708844976842969594045269120291372975968754421439315141950370905571981846227133479701702604459975857989562560499437198746702027307093456987601764356224884890454589183828889228105640119490160413013353739010955300493066681154487993376210278520186537009987624653602546158098928057487975194864794386478147256399069553182044604356186185204078811237206031354889460257823980602200950517616620265691285238500768052727422742718814523254218416729464120394547186910239804415424133322560293223029415652851482811711985256366508696175108189516593132187344719355663290714340630302956891421169219934268587440824707232883886499139292574995413568512392998677895134086181594963018521682168017826751976034440996352558441150994687547777315164382436896892333141649106896097816681035057728185294903560231784929644978651515834472025215907616239381015236972777998674786196554034157562072119127960033126248556188395220502403548166403879995768387944770150546235598267769261446162968246918758630765137014193586887382903666110334810379250379883573919779032367468114354238783765132934672584291969207423723482085911107509982001813485581478784520501158291120216728123747683285627550613608691773391727648407445036770259888147288906100957076020346285639553093779359955439737216417446421600941434872513465061798145124235795911317494984444068228775890987341189764750492225608733379693330742534969238401801202909313615690494818383927566750635392297387959954592162304315119852327100161682723513312960812083170405091488027212422243285716877066682556987420408951745978693048226710802082493944530039016489973553183351639055922173608104596452033595075298045982299759221975660844931091456068874490037253696738368188460090115333718030048972919747559821789363509042960656704132251224938501457085827645624442094643027348481872450092357418422683074087936037206607686502870885023065143437638574285178491955057914607932630362287904714990956836215077430358459889572438955179966842746004742890576621001732354824715744161479272808687688415720306407676575184456088718988780785967634816176499287571445105725636489134903416832468541028999532889679970745316511150534553390330556695760832500493030369679393166431238046871651985916809822255175896344709383945592317308364823677440353907514871573750069429592712075899867342206111158266294453964472551795014514948444531684407088142614730022465336773647997173852122308808076319911100604886430083125618303020425456658329894117028232462042266688083771354849513313784321369626186948546175579281321982105288932273048614007487169898322195351602777398341643968517561017153636738592184107885370490245924443969821211397423011913994075413950388484951379145992727661528396880975108055084691894174700863476058504589649380355383665232043436242013155543249073959094129728942374766285074529143637229850045902033613535496206005386924013770354010272770936883144074775699636974828501409241894011562764242706128155499978923502558070798671443618873884078911786947561081361288362297906764558933062502907998232873150743333752268863703611732292271060024383675124439639030435078281686444231584025527171284577844031209065859950108822590221196015591589574642161252020596339721977250989725751673181796495705955464208028461169066709422528164914127924416816100485464261679986034365201748780139670395264562327207371692412430971759124635888520276886844197440048369161009466444767830209431152524293005822857733890688154967641258067357647874625350934136692130981440290901968137494816580982165793370860309255093729559514282344167521651825707970684355281346269156924455188383195197711083137733742988072271463441351797829449023204644754)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3941850151993125098955074541570,2700650360008570948939381839642366060173320,107066489577455947733575308234805715739897082639289666769098761,334986226650931673685770582966497187850,26611551483382469574447648922146827,26611551472501989533882590584608780,334986145461866095072833575474259826702,329669314667782341738987399898625218575,690830155861366285064694130046246634132917361060024339440673096861509756431178385439827048423083239065648667004344337,334986145461851585602031137876040488978,19180029382980763326010922409612572752151484435,10293792992105999080775931811881292954317930994961064512145126987263556322223232182611705379270760828692961316,38332820853850018399375898160194097153800644491468974788948191430789585266984440819709494198679735376603840092198,25152634308977391963178421179324456,334986226591504511303081021705903937578,33103358707245695955364507380619307,329668746621656901094343174866144335916,1481023850745019897055898432343699773167661,301056916409315745814026287,36750256177286386817079,73348740552325189605432,147921341859513336150045672232650900004434515795264036855136416305350908846026028021726409536781260858,38332820853850838618397704721648472429238620569058262049597443939475741932602233958913492628539338357228232087612,4679299420636255572522056960751244653256368915308543571894731814927274239213344145216384193128178569076381757,38332820853850838618397701240385862024894392610801567673109806572439302006842323481642245528135118308136385091646,33055370911573847479167715797964164730776668257086739584375138163323586258023438902217247498427834174695285222391363311605823,38178554669698274065994373417229915043085987762991003870976829195838113808566761941299289065990973618922252913363633194506304,4620120444983294651472949791398200293001899287106980591213743084849418632563086794319749661469251320549375402723460094018,135891462873206770565996942551464967277638670029992644850885834639801851256811593283807338869347686468,39744295351999469638,289791906470760073696248072816679327818,40288013329350044784718,116206239741254383303620269109558308840403789767946648656653737167391000380378105358409287837423867991,44715231907040337172574,2991094064390740015298436864097,190364379786527528689797573576860951731489330010210,1353055303008051119527581020855715185626376378377836646,571203542558091852273659990765776883245997092754539845404913766793239626315524475497853753141867673917547,18824324433768419273541641257097324,45600675622578395650160,329669233399488597660252964229349906549,1110983119115132067228796990529852341534665516094281693597689379261014264946547924513117911613049913055352,350923493178663382704348382329758357626,47371563053654512605309,311059554472671179879322269065293731966,4437085405367838472087873820807,10128661091754713874901453036086874933544076952163516247361848228410926179363979851762444593305301063271815304,287035709996602106764258538849055959921313593246126771544941026954741346590878760699714718934504354999048288776478537813963413643,285804709538530755002259443099572312204,25963316598693233331240442138237069,960902258222614629489396856794640301671396597836126352,493794722969422167373864756555208485529003941465608633705212263811217398718928331061480769255273358372343910548740244,1829385139413307592567233690929386226207201692681955514086667642266459383665192199099315755160,290170532924128617082427545,135618056532608894925390257633038615909992946956726970934321166237987138577232893883147739006031206554,2703769857682865580741826779292,233962301564917944548577174166419576993,25111423198109535113332885581654124277511383157483258131880100,180786690887019922300471196625588623525,3268295909090913988742438033574,330047521977629370054973607,2248356640289046589891889731754,34400759436557670040780546606635179,135891462873206771415936820408667350406274480193444948900327884111728470786107896161455584521733904556,1110983392654980006973685623408952182082679505572717356792775685220069060044976850477168972299555758512301,135618056532608894925427313817348775303934027257983855473864260220590529593002845950441032149320702126,1110983119115132067229100554791723928109718941633833396926710075972916986436546969356074561708411211323567,10073617124970952174920573479235153855547573168706753193947095337476973566751407191891436152790810769106245809,3288099322646693184499247093938,40242826352383154955394987140323507,7339766774710786973821194498643262173596884406380817173682822368435380170640964165492868225249947065816029364,676029001627746633730788828445253311356858445949179674466152124434220591285856672552449244667574987997394587279792309,1486422505706640579242003248976725815695542,690804753951394562068128064489083944989239288084076177447991973659732116117221947414187765666654846570912205198432439,2069082299643335183399969785582756052768952,75909593931619380149923419917387384253316227513296012766562964547944827862409696130677065438821914945623769061562,12848960464113831284714535611809212740503681601742701697211,138856393785606277432975212465941412166211096680636,52914059571758987017090010117207048064431342410530860406617491209616899648319374906089461581672915579470308546749,12163225700840544483585937144381714395999400986186765048000,4277165383049877088729419393078326581736111540289622121228889032523950138552036563687568982683204485717799972679033395393,379791034609791069422379049728632047122586066687623985762342337671555453215585337913136292021692475015946532814924468160915675330,777482346053557049732664240493537415149643132254263005638367348632756641431007497082946065777764859511577062165654670635806489545842396105906372,1666422261306548705665758035856635973323084221188680614035776406318108879684125262604643965125,2060145019929749903983484868806,4697656369090224592448015625873772876108929924184515986198161277417092480197596107392706877395984139593816263,82523071487762040250324135378219323654479814479639706977333479477998406159874227143405633597614477784976478804168,52914059571758987017090010117207048064431342410530859803893101021060133631468723106571346018369821925768104614089,14604483842678171126063670352779469,232138550672848360930056398,426761587546799704031467728,350926333013140101358080030046031255763,290167876592982002906994900,36663613475681846271812945831373013539505639246025000904132392460279191766,980554908393378670689491458265,43811946043037579180002533047441626,140911798570491501165787385638741743836,140913745681813451726148126357649234142,8762912169371864912962428359252192,115656466502024082693418437148129401059,22068044119972070678404813124016357,343612495882255743783493773517729798376,22392612181561399754918322407315690,34888101768912445249696905690585323,128626952999588363535025632936630347485101756389613,20689969393986467130371974276323566,3054544020875793925599562040115575592851696,26936278010966315509361283783071985,159526183283815438914518523382678690036,271177440786321753299694869087009904886,135891462873206770565996920840006402165277343040677105012759917254894433325601329212336136353937987832,30830500677841159234443774994192641,36348603708474949819454132448696578,3288099321908715335158465960196,81921844586571938777098213476977963395688841291687218952560228700547661453574926912606510005324599991538060204293,4679299420636455821306673392463593316285506152957014693173549707853178642714126896548906104901804692900780296,334986226650931676194563805780498979114,1039013191181001508204238761277505102857479015263411752906596261345661841762750019590053534044,1110983119115132067229100554791723928258010166835063164239673743735802856595086142831107145413524507957597,10293792992105999080775931811881286620944145423880513777814764769985350928631416940478641753773893985813764446,2572472061417549924420727775234531445439973358331902036716634531605990812484153850690611749518289533343250998128841693536,29207858387111308275094698394392929,788480928663261639265845496811641588900208936655184721928266205229589715933925609886081162295617716853093,3169243775968500065764688533863,289791906777763158809924318839562705257,36348613611995264138558119378983277,3248459852176353591022632311151,121318909317378671503323434323914412153728417143153,151845287534672316858079847018081962738013258885090842695576227876559823120162145174907538295831159714296858544801542180919829273083998476660,82523071487762040216949337941348004761421552088838335715950011299347431970207712569449671364454147198191067568501,2373975297808347677849115158994580443404663,149835186243698472373103119224488153140876942528873041557397010370034397323217354529167997847380007288,10948041819568668418659565812798846891606825651020347424169588195146505209627900466939683953285503,30830530399282434243902862874024323,278644593320595867425281739901218278747926050733860478624069801983688388483461,571203542558132593987893883980033997268573712254041131155097695528073662530665095291290878538135394949512,220671320513212979390765695513290905993,32373003811553373743090384714701194,27423036036831769076487460338375052,3763492480381030438511077398939,233962301564951795799818077683256170909,233962301564917944548541147577282632095,28559851265248772581945682073786785,3248480404210452950499029424547,334986226650931677818183599426451020196,233962301564951795799691952692352555429,314022468434759510344411725401221368988726203851077901580338089948527608298490883044951806694650661156183058377972134,1017796326450663813898155357799849828476367701811501481,26936753373896624423361110571653547,26936753373896624423361109497649581,233962301535207383605547890398465104302,27098388734991847698855394204129711,329669233478722805394613746869342837168,26936109630568790988305223232166321,99641144941285740766375142852618590250135326982042343091476917,334986226650931673685770576361911228854,20989287219498662785497102128847054875329654149557371835964613559759818772499122181198348806868217085716501802124505947327720401741650360,10544838512208173093143353877486380855474323731895815510458,676029001627746632363523444821889853201659410809170534923254011630931509719128598838458930274863767341672042116258235,287048352732355339794367994966551685154157234987521866826422584180189292515611920715960704797250133173898766136436058070710327750,32453915510861569230414072198470088,334986226591503298392764623382986365385,1256566527356689333952323081477712880432100413369664866353471210051263394948557655901149668146533491644875,36348613611995264102502930590767564,289791906777793382988576456890967005645,289791906708468739755433353964437281234,37023411596177913259443714764444844770887064794439355155394076377649421886514493803744614423969604315943562239834348513761750,220665883688493256400344882080453663191,135618056532608894925427313817349112318080523316535528469602013004576826259117542911828970707125115352,1484759985762122803635693262647730363591045787099077082,281816538654496022417107622021683223004,334986226650931676047007867593627015646,1484759985806724294032754399987240278561178367466674656,1110983392654980006973685586352765110982092517918060454870013563039104737822511766683722262556623901923811,1484759985762122803630581986484048621069046937130637796,46825518616197769787405677231235006635960620501555098592421988085984074217,335788009321352208133161393290579773952533770854505097436389528428303682775641519129964896998002182701109995882751832890431085035,334986145461851585454096897308658244076,334985658634516796935760783291291802093,297767842768886324823052404841415875054,36348613544294089822331009730648560,12163153803728328555771884576670774241985103502910233516529,335788009321352208133161393290579974201318388439825321969784909765363075799789446159958511940392133777764014002685997930707524084,354245508532341465924518042068999903733,5538029581334500412321984059980921676942297027517448001415402952402554965357271349198352797945015501342091017678751898102,252563705030939839641123597313348868599,90988825629423440748023746096770632027795907942906,1227449845708377879215076472638932365575773726465426864703444531413332777675093956780674658081184831085051,10985832063390853475886201423884777994707982682161387346429,233962301564917945138836955728106527230,146158014537412770162495088161172755911877136488959]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2870669648003633664963395087225828945398059618824285604560468844102093126661487929947525515509799086116740081015620464681848202342345041297791492295147298238153139532933475820803471461360701798087773519344240799678926538085440578847487775439910822538122569198766166912793551685785677287750536761301931615345211591734710256714838260930810888704775791521304944124329822449396173878662378456529932591468661225347750137825137378277059021881296296760553116331561733900166515187151563843094381499347937279083762142528707882306303424366185255023042717577443628632473599621322769089607832324705785752008299245491117479621936583431017584808594955743539926770542112234852482616834308566959476719985490444469414266291386216999716001182639469093419425751588291158033625408866925180960142794972307584185069191913232217909316799251792685092699275385769457308388718229365142682274591905965498245060708138317936289802190212788456277499321512952664541141471831003642800918601945756669262645847938624192055690864368448768632574189141473976683844699690296078475905973302534885593943610845314497148152710300524342111168842159435299714019553025134934432836228073891808084906333560121404450848105160859210373493413341692997341905608802724302677051078480419419665475556103648934716268744355001586275862588206218361710710026405975875646038878965220508728881224245957738593321665773353066820508548290780368321151459574927214775504839996286036355448523146480515734662107867993793200911764865380769259230726609477559205439445306633957976035081264908913754257707363810015634793642215626458874475756226994902651978680517220808328940584881976574866590151654867454605184761274128788439512306406394666376985799329001826965958644443466601546099644046280694029060388749611971362456753015256324690942281377799158170891348857931362433219616495705204439778015227709072453481147927699770875338685323364370118793330903360582934938386180957098759244334776471558552313570338392278413979384253162048562210949894937580021453704737516934878801172367687446478628267546405146830710837654904929437765077641073107045467760450107206924926848281584002898245640692886868601156266032625087122965711636853481690518602459537181606510436970177068839551492655061677752348576118065506464466019898790615740901530380673727335635866471964971289325900707500408308008237901208010973674063938810460034109701464550978315902973847266457757392684869813451483630660064485799844236845087173887036260129451559440030817904816546100932028095701822857998829450095597503209119650911424053169851569869930359418652166978468725141209072159099920417804954982516078104457490140250438611395295182008621566877452426844127234807022939212369848022316047762880782395483854089085436240429352176127279404860168513528052193814731590112175973060174798340877129334635116249316624829254795086427870600683372291085388526967699863985717465545250010125266456162225486395671545908248270861595663771768841887903130406075467174102346975665955023006641678740944426121188324278013472226971040643265601318782818344258347588650084731381018426215551938700694298330493231308998080161004616981703786505632350916666572861245997962382103963286333890222133651277936540754401303299498186201508218612773853033192225156183430765745487718467502448437739259979689516582664958112338214112102971477458832630634602291692114134941265135243952400207116045666486365325382789396102339684692853299747975025975954606996590803356565812436116922435974962660214158866850753626297927855958788107513812231791051914619834434976384142386216654071656560818519622038823576822439904504553949645650297076268861745376408877865543985936224047704156324355391637437588042328471571536574012596292559265004289009733519932091760045987832616782921560543609695089178366048893315573918625933578466)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [85178064450114499509827381686190224109552315240145301561154052,3268310416200443119517873314313,26936278010965872715445920715905556,74707121772290723267907943952104410027373542956872818447619615124739214524292810243558443330989967541286199204377,371663516737507160460213154395567231399213019983579277054128371061187923636805774983118216816648907443465288515119956397622663707,329668746621658106478640128922217880093,28559851261621995051022207056124447,334986145461862468295626939762938223136,30830500654868174100515509490850338,5538381762768054306146102431564567715496646440844580703389455717816102482249940854790474275705737094012090733414819404324,46362007353781273774376744081426095285091134667845226951093394433261120242400627869458672687566171621422805898475859853023781,2700650360657697224210527417536525614094889,289791906470745565996116862691509180972,3248480405686282557185776163373,2221528797427796945896215346076442461739568,9101173711791161894743776230670134539945260503500125602804112169126456477953590982495741103490054487007140403,26936109651122743585088175274859060,135618056532608894925390257630277674716946372601081932711742079256268307127919052503731289217464113717,5229203814308006351021962566204,27423036036832654574369339227609661,194748527886597060954438363504550474099199276325439,25962752060549764136460023461878336,163707095806951560260609619291902027224344964635203,334986145461866096400999148781347543620,212690516020800142246590349681066220102,2700651025758472938690081447459029421300296,32373003811553373743090387130620489,993837928415444603526005577837631785334039746735970894,2744207168724432299850856713951413148588741,1508731535617624273299908129223384502210182256942127817,233962301535207383162880075824964311783,1039013191181001508204238747767911080042548083378329542938556112474425979931995148024318892848,27586176758401172406582488152709940,40891863459698679865002054337174340,34238985495089327422093532638321477,13364869760195802538687778451535714326724118297472189340486,817167953395217140468063136722080418298262433166367570,1193853674575710816056714608685328287287050326337762147821479648760955918468022010379863671864422847060821,1069691426925276478632840239959,4991224191936953688893212044959451797072463820565426753295493375464771243927418931359347970787650498281446232,7339766774710786973821194498643262173596884406379009098630888179866840131371688727752848687878302221545347929,7339766774710786916782694220233976286283322401539959683944389388628520098410758052985552702931748447911517018,895967623866062856052574970645211818105752884692972217328479176740064479403172333907157799076984105573211,4991224191936953688893212044959451797072463820565426753295493375464765802070275887129733444038927211229715292,3763492480380742175149576854365,329669233478722801114410671000509651806,40888108580347524619413193072307829121617623618071975962996681731807406030255410133416882232006797121894974856031,60127369418430766422283831052156755972932613466791003569681559150793407991155987007493565692743439702205524974432,60127369418430766422283831052156755972932061300105213107297391309193706081092029389583837544756484840667176082273,60127369418430766422283831052156755972932613466791003971514149930156393763581444302521836111045787451723484339042,40888108580347524619413193072307829121617623618071975962996681731807406062939132870083090275831424448934707305315,40888108580347524619413193072307829121617623618071975962996681731807406062939132870083090275093392543205600369508,60127369418430766422283818121388336657345773431494914759090589069315160598544311156693308134669977566198867532645,4991224191936953688893212044959451797072463820565426753295493375464754910374050164755618526949818755444743014,60127369418430766422283831053674510510956918390439073826406759702744506171341035955514980543084216268826068753255,40888108580347524619413193072307829121617623618071975962996681731807361450559700148496414788173573410185728334696,4991224191936953688893212044959451797072463820565426753295493375464771243927581240163450162123165707339406185,60127369418430766422283831053674510509147225284339813676806547308954717659771002021705722878290261291197165312874,4991224191936953688893212044959451797072463820565426753295493375464765799409710505148035486161367924270537579,7339766774710786916782694159525573404229288935306775267348924133032858514166265054701043463889771219812195180,60127369418430766889543225334403380507971801842678185802113688205533753383926274996237357762612432066644214389613,4991224191936953688893212044959451797072463820565426753295493375464754910374050164755619264855610500845771630,4991224191936953688893212044959451797072463820565426753295493375464765799409710505148035486161352529497135983,4697656369090224592448015625873772876108929924184515642901200460587647407417516044656615702911378843412568944,4991224191936953688893212044959451797072463820565426753295493375464765799409710505148035486161352528423394161,3307908781126934531351048035186,289791906470745566143690815281185594227,7339766774710786916782694220233979000602058264172999646871920618440116062449407467584809570733243042390711156,40888108580347524619413193072307829121617623618071975962996681731807406030255410133416882232006797121894706420597,34888101789465955160890588653886326,4035079456979229428609340307368672452487386261851408640670790420538883200574329672202483541162705444396731763958717979512,74559475514347272773097493258979543134673331359137829777710026713429112418981101595276151761589049695645993114489,38332820853852479290089321948391280394131616681039781501636241012953740237379905205586292476526143779146798570362,690804753951394562068128064489083944989239288084076177447991802005263570029742388248415194051619595635730841472179068,1484759985806680731905747628984504252986890013358955389,3046582858441140183781399381099951914650491585245007911289026056333096848735798195626483550158091571460477215556767947646,1287211732447286754534100805216910468709013154256132992,33056813345142236623019657526957596663244220372591364603850706894388627306630696233555753780629222583751149397516774166076289,1341043953006007098719740008198173119256661470361361283,184143670566337492082947009760718633641814628821218184486106016455993975272873193368515625800641803396271045286695233770611645316,40989747231610376969380052891916500756996873588845864498224312989416974660106330863898975449242749265029969549713454191975302,20989287219498662785497102128847054875329654149557371835964613559759818777437242987386610530650733987360334522373995156211896962087230345,6621327746145165,60127369418430766422283818121327628262605902839213267027581836899851801594087201658932364356939053218426007952270,1484768762309598666152902183735459308220619613747288975,4277343923991718136457514609666540496402548439606875453743842282697535374691150323393020109698747445240111735212653779856,5659072544369824252462105337918157731565638933565176162198097909666813574545209923462892995368492152998370688494234344337,546330414350060317990332125799216692402529003939438540164006255506,34014232583082358616608751840467900200392389016911309017167114818950372243,5003631253708308473160385616750066411637542936239290926421870911183794977589982003909937395718881475970517565619382098836,19262901070472502138069759105735116870344942368388734715539118324293468368130557293838195480632930156721030181186772851530546261574917013,1000036316576575782232273211957880162062667365671110405184629498578112836953879162044629609462471988904621743123228593472950468943105776995638166,60127369418430766422283831052156755972932613466791003569657039222139553769422253455059160745805539876250587339672,1921986594145951935965295767297415696194461,40891873363220765341768491141438366,281816538773349146078086672142931598239,3288119874385482509203531799456,218668147472155055475162881373266615203,40891873363220617461566728757320612,1486422505706709907511571975740275187358631,676054403537718355360089490008692778970834751213038159076497154455124573002256296450584663662530535083171690452196277,2308641084900911383697794528023898035067833,334986226650931677965757549800998050754,14986323062073815798310778396093531965089322685709607309631277315331054431956624494084533692505081,122767958524508699019761896620798402580933830155978381550596731522667299956909127818980854312955124733,5538237673780988767109853102151211245329078281936987689328636591171695766463724553119706763330409211282096508714893810687]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 612791604447062869695208395399143084639888089523850185155125390650488670227116993322161604212877548766688422478236349199639787819556049938645150848969145125238352987420116937269286995562229148135770865685904693796982216948310816988424887821130955360499892533461620888179818531523854589741542603162508271864114398128318514021138899327612058567563657385853445415144098468908684284439289259378715226744919075884328604439421238655471163369729153336719679631962124689543064197143129423264533047671625168045769094302002219754329243985332338047147164359880760233315057190578729651382691895105721892399068955499821962969740238319609444759918383418630702726170300706508212680182597058536198399175374099752885394246402100445249422194038691513841690047021415583630080859625238371351657613584011085825429185438831950152029579305708280423259972328086620366962189320720524594488904294139700238557444528180280878044782777858966545036261319904876179137077294674366153265845977652193667110575137146594509690703998707401168988984839169055091267591966523442931360825326547968491318501060824575354315865359043951498719001020741947502625543577318000471392562335510596680754049963712283045230884192260731497734067060037474346825883348627641953286929299730077169690876263099195211481473191392207386500423756089345516740042486362307295304114942518560093750858071502921611346788767262323893016133643936891983475378392676418815907096829475719262236813028768283443027980255842680330681659554313959907393667058973247915358779513488070004999311792622808781771153809969640491353515246982979853259903793466716971869100251546091368578081499625050754131822914826489899690263476176618850062063934505038716834102382252257810529404102247575216996401258995842946192750818868385703682354188730892919700091392133266378159750466195751109903551598200483590606530267709803090692613717703650757726148754816040562711142510113048357062820779152927988278607984170574129144891808786550625559906108719186167103634036992426131827982706296953701366208598933952957122255206229011509995770343201612736107009936846864894595459246769871776343642643766161208427808708436121801030326609918200167316427715485651081973972780783746197420240307353612349716497653875859304770163678376498010024851876305492924477861387441470815127667518755154894291364492531622978377983151757328099768780982606883700446844757630546783966009026394572098377451873449470145437189520739981366488486690703927115821938560205061728342448116342986759157037845595219163081600228007011143919836902464251423843548217433399886639034599036091499952591567036687404061841751715060147629600871111638930544195535413345132033306600612774884063686858008610424961062513886019840381666039967670797387737021872012404732449278922424514152409163419705001499523910049341644435272231009479664470142272600566483795487008410772461766631484980928577255334134257220577237909258473167679108721195835542905032157675455650898175240211639858080066690717970441064556556230461941211762570243106483383279847865677635085805762002134322511913809908464559074858834278085351363599275824111080493622144608002144387755665159843915598314271782063865080225528905744139504171679781833290996707756907847167771224236725056720140596327437712619571873569785149036959210625417232818763087095898462966337470959600683001)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [37159741609703309695206128017841153,42269779647145509667787327188376585,30830530399283614961624373072927754,265862476172035466043379814714734517260,26936278010966315509361283783236621,38483200975587119861334144007157947401084353938919552146646634173134007561564291438025072291083506026202158701582,233970172090713885810467374305317526543,26936109651120529921753928060541973,690814674268660639956055894813862247791460716700802240288963960135958085172775660842927025967117583213612022169181211,48253138119926265622074604223839190039467764091448467077534746218532413533014822374427846393870799199939602783262,676029001627746632363523444821889853142370242616875976735278631670351316339436795359044144871738427856213012732025887,186099059659946522308851758686101838880,121319355060043456867103959883122723962839407631397,7358262587885383425573418767592816393283008872178450665010564215457634862690889043663957725122195958421101608,75910786550899694987129829396350179147987062154361193556214869716737518362902303102104050294657071876173186833451,138080916350917859721684780008854730695505947660339867351399688404598697667342516292685959705112190003,38483200975587119394054370412661989492824102836222276339536394841459200229594263444306631081745203090661339929652,4697656369090224535407027638279224401683090752451442321790934540344387511694796447884601659853057391476186165,38483200975587119394054370412783435943172969658544440150473052745100825478704566952251717828785306246575927958582,4679299420635788313120314865491636300919954908363577868139563875487562116518706597386692209152660186117282871,571203542558079628066444656084374640206311686054684643683023340726729335938978849155540121528506922409016,571203542558079628066444685727149484959272524029872696761507145886488426497508087879472329773038247713849,4697656369090224535407027638264403014260741260775451631525295703168855346533824657607539882909063838024440890,4697656369090224535407027638256992320549566504241676663804637010573789577330560480081225867818797949532609595,4697656369090224535407027638219936137453925711504349613927788627622078525095416416817322592758278358151830588,571203542558079628066444685728959509349173392660777018716355897245630250120277956267710215554450365455421,7780118508980880667383824536602039087287899556357228392291489005607488390551335458674967618322448116059577406,4697656369090224535407027638279222591437791025554713341824099601397761599936979080969407798239941572385938495,69726994941171829597954668122812816422444325089818278902048903861045616986126004097124247633225948224,74556815046993198241696194121077148728131198495266198646055103251652827689490454593302220009408428309459861871681,571203542558136666567633758116974937564099966767744368157374838657765044580051054103090741743981011508290,522115065303202436682258221922130047929084956230747864475796071029656519047307168796967991619768507930841384107482179,74556815046993198241716565973842245669158973313931235961503914964265694389591051487421555027213767750783321873476,74556815046993198241716565973842245667348948897025991638470610157633341116140157222614118142009255778619471535173,4679299420636255572522055746479439110464579718927498748148657701794670076554166031233631650099578581586910278,610794830774939999165052703019756235863277630786105025441664948398382914065053646597869041475687736097807569260747847,64636571177356526687091028079388989960184355948934735370965699130288311683614751948306760328007211820520076057672,4697656369090224535407027638279228020185919879894109279519586610378737829073384269644427956997817517708778569,69726994941171829597954668122812789432878173976726281497841712194991129493402129921200275651630832714,4679299420636255572522055746479437300440162813683175714843851069441396625659901223796746445587606417736571979,69726994941171829597954668122150221791814204570409069124240623024734080322877658194019625980599049292,571203542558079628066444641262082371222869148428509436749069138189213887199024936900960195977582125096013,69726994941171829597954673550677400373623483477215159873883825224260878438858295455657126410139573327,4697656369090224535407027638279228020185879433392090324275070441236230569397971793996850683604776408898968656,610794830774939999165052703019756235863277630786105017213740010442500840199552769817639841027279912884421320369085521,4697656369090224535407027638264401204346752297079777618819445164612014302878777593725380863279692061754891346,573444380992459049732303178495453909810855322088720858130896619087630913786544613836243727276485380250707,4697656369090224535407027638234758429501999346114829774693602933736669639132322094383072124872926710521240660,3046561925524084702771155128831951244008337781221723059196274865624118517054714981292874728124782626624770066961458633813,522115065303202436682091335697315180574852685050714163355503591612912697799051318879309261155500469086261061124987990,87771946927980508229801860986916272012361020547041704097687094064632668789760238477282593391058721908,719027789234016323418536845204818100325282873085863397680740747131885607228039288069968004974840566095096,87771946927980508229801860986916272012361020547041704097687094064632668789784417731778855895304346894,87771946927980508229801885412804189625499266589084794852978958948638927657400580020224691415713684921,87771946927980508229801860987137370538273751285387451926298369298827013043961019652962362033472380362,5890275649405061721444655414484583112816981340741487337224063633119967260624205444857658009657911759478037974,1780226579303276608621015895798239902361396100509798736083062390075752205029814681663938623908078951733006028689890794893812860820991]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1512982172186890190555969110749824814619884112741271976453999481152030315214859642761490275560585962032573994327198964118593277726989503881723926018906349439803963386185262864802794527192980654107046650644435893845120688843630822396032798300430059411525333923809479914156078599409876815382591399030545884182430702621304192713209357160734802954426001665540712002617748766897282524468467072189516654234404152915598345696275656668371830654239616703304782495039875220636049382726435889608591688617464139118043439438645890441021719967977308053001157655664527151939928544062961111851667101250645718877294643915488763184288296951048793916562096643663504027239058000401071698542037743908850470594788823286461364212302776064933375677959528727438372878102985976424902530297403239487533976875694835537746415832355346418994085079922322444648669794229301379311248304844437937124901752234304863101489565083004114396023948750632173118835871771956448447449217460340230993055202525956133696591520914755867428468525593148085000878502092607350980865598848504767144365802817109158369825310400027874742392937479422870438833693683367823219481697008147242950679018016834652908539356989880880979503101162659617194874679869029168066436609162922248867569216253072253073169238096904483389051730221855112237924040173161989826612354589032771512968988611738086901871050525156214870753177244698653112290864066720974133205333406637059937404673756093396504106803992755235078975417841773377385515938041288869497251537857475259967792255170087830663558330261913886284395688177099276808321530085422352180199462399571381963082157081466722597234656600848230496296631291146219879806423374508040518844931846087369553887187022070826817189300313045448527650240469362952109216759720580572033714933856963847323744868957181902207556871588302558932686172146507338731955661962096045392193613207802883529662717433597044678660566546749518601485770219581916758307246582031948688351542109528543833225557726462701238464500634176201916933151981845074943220198800914135624859952321578450342090363172137529927369002443312319546448157225779919428896846265112272563464687414372671072616851820624978313818722423181929081044901681519954464990525900363137671272127482933697580054367276862899106840622906111007207455490195879697205325374882970297378820357268430210182598410655201404944105724397254976594685209687901461088952260463493005512147427927005882354012460224559281632275071001083837849446574638760193776208915164062675631144429970115178803895961650616757724892334794821025367713904323424996181631527572426739580477328481212838243709917644886077016022724721002005365229204244458238980078586384302098761662627025167383059258160433900502955256982444280694429685542270704695125101262086471372404524044361284510722340760279941527836135926919015896725824002996362104110110589051758105582675187235933446810897592898137678757724663194878371195258300887648364578663680531308844145593388616952657885924419524207349151718598)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [314022468434746069961913993008159678339509611422722752618916116540158435910712203676723147035658019969953924282162760,28559851261621994870869425868545665,233962301564917945138746848550918659760,1307903929471679154482511594696585416978016801879431368376122326621896402888601710045199179582,4991224191936953688893212044959451797072463820565426753295493375464754910373969035117203920268122966439599936,403911451621623759450479574219544349331188945145888900322433004075253013950032680838699099047472557708968687065734982,281815159004974888111431009471082798920,4679299420636255572522055746434972233657764169656396730551150626247893255115757790443414359948793101714300755,89959197652763520154174373165910656326328008416901842020379541005055171573090788794502473988029128554,397747367876048603838521220,89959197652763520154174373165910656326328008073604881203416247896300797461432971325533245802788528019,6037059560828426298187746373217203442075697455626162945719833886225208075423930312643379360373288749783687067,48556316499650188681116,89959197652763520154174373165910656326328008073604881203416247896300797471336491639816288001981521847,89959197652763520154174373165910656326328008073604881203416247896300797421785039407347897466494230457,81323718670212387176451517190707334889898911147123969156395550539259545656668506529977260082953314499334609412045,1295770039933903067565511802582902303689219725206145967825221578137233663317916699974823664223844570916931456204606007278107024981959824914882559]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 625733717363989340560480538205099928176574347795209824740835838792972654198785273913733454215883353354233859962477308607739490340959242934154518724452864889941707161219104734570621140325732598200629443099039370067875790309520011215042969100174200625503338758768871179364327546690557851527214717807854656000128878165122299638622439457245773516253211766040999366460717222122858009052034509978749324273345990267957291550898761006859358861100093618356762538539484086099298652942817816246368970767153461525610971374781856721106978136727326896889478768366599239018536219648043153377446964166123193823828953822507849723991029777736625550057554134919702248028708115471548357656113837121118370505191520598989408825989806356942265421261673903308451101416059005106061381525926700178708369852121678971146608943682812442706505844352712420806482405649413910084986628300444876855735536009747596234875964118303444162871118489120871100394365385205170546672517602749605912996652406562836443242717791385148742257518722685603270815799658626780227096679169320056518068353629652795273443273855211767062188990198030846728401353374955871625918089947947337187643165967406163208805397670767159405627690340060161399922111507866326486152887488369830842913919936922487100931906796614160194416238596205755043565113179388144585678491715081167266238385344165839190194926282752135645524777439965139697009661654384908926630319484975453590581420408956576858577856884532787187297461550266655592164624493293510043542701964082484261176982255149996106277280819747921012666765980489315123894869874995642130782536478273229001953185865621748299950576096395002065692884983388674608635721494904555900217049873557083330915354181055226265151837234365447459833633737519196969190608849080591486590110823723186284171820100262864300962873108827873484332890323673767320805481041307134950858344751761056573031678996750024335705086932391964859359071116683364793109071533700912829132407067165596881960266523336886066590774222534310226999145540811680751613125834501029251347704788144429018038936963563596568971524086443079569007363737461775276247936949688028826152590504277236198552211603039295868307475858045369718226048173426977926945232148777784529443279988460241886361139255024274476427051364954944580985410192812475899996740151436470848663496139932291613369861391531905764874099289886377585702257385323720912160911268990627786973736067976976860537965370290586592478124821792260097839729554624097156459983490993023534627094472447422646165489588092376518976343690477509880266576378148089764405845859693554653835394956817342051180818657677474707160984045533539525530394258086817749986674449241171620025039293776294653939285963708892332200452107247413717050699954302524483280874627146545879870766034906509784012235942765199973221854407013410606798578086690263094125927581)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [329669314608361218967845431165408780446,2700651025271695108202441393321888502423712,233962301564951795799764034488533229730,1220730611481844466583404145791798284653007533811034789315047912460496657181094634133235116394449698136229,233962301564951795799655928293380366502,1340496505093030931862806725711135467554840296178086348386300573811566503684815097344133538152,571203542558079628065776782110613898963154608481396861797770593006695104447234688119294858497450183860588,522136709471645280329286451375310908317475907514973654009851420278539806995658327849753890733331986040255812076675440,289791906777763158809924283651164086641,402582038136814802204467572,12677856786576779144407816357917431345858714669367106543989,114988363820762837567218544295926669788,8511596062154764355209123821714727565097132451555086103048482433548085827120484119706292619157985,8511596062154764355209123821714727565097132451555086103048482433710345103949697483097870629446124,8511596062154764355209123821714727567708553899035275615752653004565882065681791299385356504375802,184600320094656823069781790309294353767840525935546968446104395119790541664486839258013371486357929617866238744724211190393611353238309806591]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1647601897476048248161856745052463349149905079050165301254574614402126291018095961795000779819807573638304553660081926922810630162009947031283737233040395951492480819179632149664241731038408043365033255847313726417792524258456493128397271110036926407094787870235278574493219400361956272187937914366400293859516634009993115168155440699591632758946755118082020658366194902584923075865378048711174035846552000553360184881358551339838881994023424477111994090228764286196342991506583692040067835426495931821917819736444336281723908856497412218250257536350792372106757900469988353410043851302396876400353061906996495134111122714414094386564388595368364120416131405127120272424016777670799067962541266120109113342180493759534952536519820649145148895203345695740060915414482530455604330020807527425938408826453626767173501045470256601840943215187490810526836699068410089064034247649555805901176352379182913694106634748124007818297121689395905989168305102453313969141217580594792683080904625717520314152938357372661008101911072740861746485655592966727938137127024281782965065172412655375516499499689578208016469054555578422036213284612058129132526855085607152235533344528997445110320792270611924691375481795485588669906021265379715945302515646246602333829980429296212150754916562567096616953421329810136844401484491474313345379644493185280233397591524408796846663396795655623494895375566837744211272399799241306685290393514972109481098360127565067720899310363484016554500872444980052880186050203244521214728587838263810917596986818735058215592356509392881591799325715375536624772123082060480190756875422650262180471738768180453447294167640336742773360689999351663243430270887680183094106055623578920705837090978383143088296498628082637570351958568233347424735790185122576378284808665708573649110317385398845665751206454223984033258673998349498379429909925315544176053933702435026422729419773840685041645672826157187470144704508258271062291996199673214726785657303923067907634893212615947474578767941251825400307306722963592331789830154752285575109450235955759301183392077110546185769108650048921181310348480895780912488082404476884947842835117103236169567281326691174311422431282217296166059722250394786180471770327127014296129360783923230025042091458613905267712797235468960778894088535357820643403880043357356958682502448923815984739971106184535652937994025415971616133673829214338521180555670073381016234082487562995230761114112148080031650452478203316923930885300044539056327430065210741762823684923262374457602080171092104960479213210503264883517868846279562362402319305316960194215676544819404130059115696889353089346723376758892138093340837606414663321832170506987330701887072820060736192838675165079090195668339423576009336728332185178077706397429815135208711852549621194053875903199259612695774925448495910448073468128825001108690174757)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [36665756832581306436978679590711146373297222077351788403636435744110780964,7339766774710786916782692641771037189617403983336178886941770717622226882630506533138181289631570080299065894,21073691127130314067942844966981460482263718204296420336136697683270139309387878527267963937702222528775726719367490463441448,30831689114788491701978873265037865,348265605361961126402360251552511631915,656327998529549392757383798465142086261961435307321647371542175396698550767770809175091723098894069794846779203756588,38332820853848377861036797125018821102028414942340839263554591836930975746062959686870709687057946897041246495277,4679299420635788313114843399050149060306202995891215730414378886344113250251826094033500905991038965043536430,4952056379684330959547406393903,4679299420635788313114843399050149060306162552679603091862303206498494414364381603126595783605327855123276336,4714346501600092768025738388017,4679299420635788313114843399050149060306162552679603091847336698579950328661458277956708442710623028095590962,4679299420635788313114843399050149060306162552679603091862303206498494409711840209157105779830831378740650547,4679299420635788313114843399050149060306162552679603091847336697910846292973047184588187915048502206323073588,38332820853848377861036797125018821102028414942340839263554591836930975746061630053226732698151634611035940430389,571203542558079628065776782110613898963154608481396861797770593006695104203766542294370895965094817145398,38332820853848377861036797125018821102028083631551308528535987867635666280588627115334450558631558349868255781431,9853441257835905293508152342999876111561006348075417104438479424599227357486756331276253327372887780187284024,9706657346412540716765059805700542547350026188768647112519273738878464293417093303559772139973839736247788089,9780049302124223005136606074350209329455516268422032108478876581738845825451924817418012733673363758217536059,9486481479277493851650420999751542201033555949808492124640465210297319697312598761985050358875267670338544188,563283378393144618712135189627885238807623538751556507980103830501903038323100307628254555605221614141,553987629562411690561992130007063665803376150004776678770693366269710982520869390599571812820438852158,38332820853848377861036797125018821102028083631551308528486951004214463246643511758324990246767085861758239351359,44293322381008073404444822567512918147565890091395452094971505957625639966568834383974534640475756785181548895311408278905408,184143670566337492082947009760718633641814628821218184486106016459286390703524573252959521873238302149773471211445284837234156097,38332820853848377861036797125018821102028414942340839263554591836930975746060965520427806924537318420713138397762,433471974672437470379283949900143730739183870784081670007647107812602754309975367536866602270192998348325924068500035,571203542558079628065776782110613898963154608481396861799597559387022579245836990066487796430913335829060,21073691127130314067942844966981460482263718204296420336069294524186709413975976069557504805284998608891431384217448792302149,4679299420635788313114843399050149060306162552679603091862303206498494413699767585427097218587339926597116486,9780049302124223005136606074350209329455516268422032108478876581738845825451924817418013766835155871463481927,4679299420635788313114843399050149060306202995891215730414378886344113250251339207258243261101822647178732104,4679299420635788313114843399050149060306202995891215730414378886344113250251339306301911541270929426627011145,2572472061417274666496929317258479062776332788610402873055333804222028390923712935881336484656042287642319830348787196490,571203542558079628065776782110613898963154608481396861797770593006695104122686423899925282587696584303180,571203542558079628065776782110613898963154608481396861797770593006695104203766542294370805888704223224397,9706657346412540716765059805700542547350026188768647112519273738878464293417093303559773173135631849493733966,94907467507471102907407851334643657915979154846494533629596563743800276703811595478505470118704440542799203959450791965137448917731297567313,641552246205901463052779158427588231085056533080897104871061565370109328106734017001647780622976625959901079328105042,4679299420635788313116335915268398657201208087855019414271166871005242227987819821499157741190344113268040275,2572472061417274666496929317258479062776332788610402873055333804222010426510382427153652496130334335479891197681702380116,4679299420635788313114843399050149060306162552679603091847336697910846297625913166439606061003799257059271253,13993059674162261238031546165115225768077971959818752455809784573631278470376374543071781378075505613572051799720377956957835666600862294,101234053484520617855349289756579752569523098736833425055784948110951863172986849844060824947216892489679248403034576752289233333748108468823,2572472061417274666496929317258479062776332788610402873060270920716491840851997887071832638271618804773056491519599551064,27436395176856734131170982212677256631941570698040171719536708749148000504211083701495649143516153236717620368270910470333017,4679299420635788313114843399050149060306162552679603091847336698535376064842002651091965513032423546382557786,20988976668984928401360413345991002527996517148783117752154086985433511308245885008440406703493767388550497408366174985714247649422582363,4679299420635788313114843399050149060306162552679603091862303206498488969846510848304139741045524548445905500,9633265390700858428393513537050875765244536109115262116559670896018082761382261789701531546400425301279613533,571203542558079628065776782110613898963154608481396861799597559387021249855581928321401529232275045196382,314022468434725911437613442048154182467814061109668319464762427222300759822719909572074022681647786878864481602085471,4679299420635788313114843399050149060306202995891215730414378886344113250251095848059606931501362879859368544,4679299420635788313114843399050149060306202995891215730414378886344113250251339227071330437335470039766245985,334955385490206921682232877648345736164291572679245627088868816767925300876042701139088009584129349895307444699112034,8141538270703694170221103742613520822629327571922811920996,329669314667792014031366332639757214310,433471974672437470379283949900143730739183870784081670007647107827569262362313032072243593956341980858714790549365362,44997404164303305083321460570770432514618328326669479685759603,571203542558136666567633758109737821450964977676902847781021973037076663069591610868024233680460887204468,38332820853848377861036797125018821102028083631551308528535987867635666242477002020189342650733728420498537292406,4679299420635788313114843399050149060306202995891215730414378886344113250251095838156086617218320680666374799,1633829685685196928285462904842085922746251744865981168477904798518597410850735583034542760633,54842253607519856987515015517983124007439532344533319747216065,21073691127130314067942844966981460482263718204296420336190617576604538668693655252941465159395622643770275266973303092388550,23594858167529844208449983543747379276386771656,330047522103732358644605642,9112358713291313071724469918955970064557595465985399676322736041434463675218433587009680813695881,9119562017218133811888422457955351878489434424849157100868604984913950517624702115488432342627113832206672789,28559851261621995014984613944140720,611520041609481721311779838066487729626960529356148583428482462688825141436895760137861363628797365167033,40891863459698679828946869039145915,41038415305645050413257527044063899564943891260972400913432547140697611886318291617091707646829940353126935667666,9112358713291313071724468704127263649931885249228812192276912893819910538127944796173053806617561,60127699691190995508231689376419149781975052825927783637781087738825220882960708883860389103562758161282118034431]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 143939790599562805997918169402973510068997845304868803662463563260594234193511147069820474621660983904297923357901208713326319530987394608046223504336002455340047120416967228492838850847383650211234001071119129710121162525735251112450957626251926548984695323573146434097604247754596966560761806834848155241774936426931889911084222637169545084524626859407886888190483058311419220662970267912988144853162883513817519883525317646683408184845659083756972125240619173039553739177965746677687199512712647688497891089694231388520024086692975196529580974095518846054989017932563891955337278583641463560707751409218622144215661061061440555224247744467840124251114413927260550565087351275457500218461863052670306608414496493783468009426691295226825535170266050236937735567774688017908281330331100291971103016846481845351971231030287557724309640314235354596148622588677869881122807801955139191067110941127873664453235689494941439777418761175355145324157436556238897396280737037231435303450718539030956340269732324375325471683845060733951248425627066948367763342214404768889270367326207853467632414975130390020048000904523656098767449969525158240579421731556319503379599544118570370025838440072005090922699936313936523897356020064732686722951321841205995817248753014418467361260181325861354098134292212705470033499450778950232690404666987205895014576054004826515457406239386688596942910661955059533811702305783046249770601520593986251445915248706780622924537222479973470121176662524098128550208680702683481943229316438837726553479683314207651121523118484932177714067165420480060159455524969598661905179588450286695330040078207840068927232591275671358905380011746313084867263891534214413618545952230281636541438726650060947741528422222131121390359576827521805091374491618181898469720602541767173443940601990962083871050787548379971634119142888096918022548780647111624709661849416747675016033768882994851878436109113195891399665385148953980809746196880149376392419816237159326107320908838521867177369555763027662535463894830209346997870122870885547250505433041739688794728949882030058980212458594942957286422860804216198747644433071088180405504098044430471064535630707704467787964769355299469839879722162682731504078720712070892930923829947596749063089454971522201131753673608747781740540308647658306612490346825440753760490181139373827323213196888745644869560815325915890886568620884617031523927865357216611339887818679726804788837104016069164960896148915427223823685599587864043379055650558418579448744642430910858059508763456579533222723995774486439450953055934000168802846761467678859739966349216781167661529118500509622965122710421995626074167844325847915256779093255630651456122869295837160313400290000125127276884406837140941323849251966199612614045317903075063704323891050359701103355975708465872394216240946741150992543953235477010829820224265158907533144684717968603426853387538844194269609690412717137234871979884432586857628418617008179395727967545243462997163607429362307805671642871353902747039899982375429125056654071197876317657241624996509350393811830397397555006672356)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [4679299420635788313114843399050149060306162552679603091847336697910846297625913057491209278637827394644321388,4679299420635788313114843399050149060306202995891215730414378886344113250251258077619828654420126858173588723,38332820853848377861036797125018821113788880289330411308322816870157542938612026739315283963558587370072266876179,38332820853848377861142727472972366767228639133817893477665010228076119834714253884346380374593441663184250447124,38332820853848377861142727472972366767228639133821185290248674769655567544060414755937647107426205714307365315862,314022468434725911438481223458589628557137011784303593110535059358076120803742506919089182519771158813365022610269463,4679299420635788313114843399050149061741806675943653724160500106220403190748294981884055213408718643810903320,314022468434725911437613442048154182467814061109668319464762427243263078163828871641568628514810221145745867812218137,38332820853848377861036797125018821113788880289330411308322816870157542971295749475981492007383214697111999325466,38332820853848377861036797125018821113788880289330411308322816870157542971295749475981492006645182791382892389659,38332820853848377861036798618081333479835069988258357116438102758273479559865684128636464636791623496646487287068,4679299420636255572522055078575825288203805003853845877587098244603324165890784172634399110142272975631656221,314022468434757271966601113966398847220960555746901872885175944121291173015305593662676662490082778133057751300023582,4679299420635788313127774349705836415503861362361040765789000420285603248284992771364865547715766047150810399,38332820853848377861142727472972366762705289684262344622804608314119358059094414814620337558063757668827569169696,21073691127130314067942844966981460488729284542865041191356809096694482057246722961221467885283291743586108539578895466341666,3046561925524084702771154761668434248573296823085955914619274765255372816842165926933196272870697511090052917349249557795,38332820853848377861036797125018821113788880289330411308322816870157498358916316754394816519725363658363020354852,38332820853848377861065320105689501444529431344321837847598326531968159681297224071566027941628319817655174407461,38332820853848377861142739906417527437328648493670291045568001885524925128917250310338044374155898682701902882087,4679299420635788313114843399050149061741806675943653724160500106220397746230586555672742728782436069799994664,4679299420635788313127277026469426628861705980114300015737626580625905117398350824665179315838313457506166057,74556815046993198241696194121077067204167995423170903087616666331695370336725277033133658349159604419043491161386,4679299420635788313114843399050149061741806675943653724160500106220386857194926215280326507476678646375228715,4679299420635788313114843399050149061741806675943653724160500106220397746230586555672742728782420675026593068,4679299420635788313114843399050149061741806675943653724160500106220397748891151937654440686659995356759172397,4679299420635788313114843399050149061741806675943653724160500106220397746230586555672742728782420673952851246,314022468434725911437613442048154182467814061109668319464762427243265271531333020281937637247764624322953650077017391,38332820853848377861036797125018821102028083631551308528413382231478440603913655475341478133294106269186972034352,11585384217219849888258974864689097297588282074762708743497012259313353162601449962154460615323295425216594059523748553470572540717016369,4277165383049877088728599073809917987447030070696834687497704629378539659966199362590445774483398888139124736567757874482,2562119433045346395328190614845970342428705025451571824622266333185420068486110133395304408164006023156605645404431240731037576308019,4679299420635788313127774349728072114588048052224417068124835036879740652900997168477126577559484020708975924,38332820853848377861036797125018821113788880289330411308322816870157542938612026739315283963558587370071998440757,19262901058964509285189956130946131261940894513477042066953825882998305213340099589234149887124818960779020266620484048884529284344030518,32890106919376285072524290613613951582095150098871415752844334435022805525536295291234376138386116927537199919124780612166967,38332820853848377861036798120758163770815178017000140596740330514436515047224678470985037465059366541380804519224,38332820853848377861142727472972366767228639133817893276797754695702335391968992341701055059318067440335146034489,4679299420635788313114843399050149061741806675943653724160500106220386857194845085641911162889191111969056058,522114914923080699307690316633651788541224793715579607924236871403659234368416049123492601329991793702867296780920123,38332820853848377861036797125018821113788880289330411308322831836665818316410942066746417607566948451106781504828,4679299420635788313114843581308756528300179436988751720336847536731579576464542181698247792654578565936948541,152879637983541557536003960001718756671,33103358707245695955364507381572928,173312929573678060841454670969847055417986034701266810117625969201903056228957208946312676711437059208875173927596149216855041349,38332820853848377861036797125018821102028414942340839263554591836930975746061630053226732698151544519251915285830,314022468434725911438481223458589628609011867762553838919595181219980581856963584168393564164173288288970994832483655,8511596062154764355230835832540841105012934549684700272073055424297983381942054660184400585663839,38332820853852205650100675203875382308629978219932066123508848393779369201683888924605398594498044342922672973154,5215248346573636838614993128776255728512381468699850453551539567855057912666249353518064779640047843428780633444596163940,4679299420635788313114843399050149060306162552679603091862303206498494412370539609449221974249617264702760294,16588313339014498360107044675720696051041522743919360915298078834065399890849045753340527101715815,16588313339014498463859475147542401174448733057780980442249099261175677579576029077588042343097707,38332820853848377861036797125018821113788880289330411308322816870157542938611362125317391505622135477536974546285,314022468434725911437613454279322708862684346744089597767192106676163921055998272322841795812816003734347534102013294,4679299420635988574142564964815521387140895516562842916834447130687072328373563910156200996637462652870829423,233962301564917944548451073385712035185,4679299420635788313114843520600349122896696410270198599736349620929682688574710216000017177223574871479526774,38332820853848377861036797125018821102028083631551308528413382234766953125063767279425125428978741870200252114295,1113222863857309866963445305099723486588847645172930916283363400858710035951599925851804975250256856982909,1113222863857309871439354432787802934460797379648483032222277089420091925715220255975452090404136076551580,38332820853852205650100693607081592365385020164962103750585533042242362012554624150226694812492701405837076309410,571203542558079628065776796948284805041077596745772870367149151139433427648764072945747031953539221005806,1113222863857309864476646923735206670302682134953869726131500978806553528251607090077020314704016150996463,22313211418732307489293638575423281073272223636536540106080451138496631762434977388535272480363964102071023520978893082306036,135891462873206771415936820409882179104461180843124142365530365671433288836259459988943891903495120380,16588313339014498360107044675720700988158213369791310324094265970439521259288791604668476875187710,99841423371315629162826211694919061373112096674483432474682879]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 3201679080498046809170290862786731157000557159155566190627516307084812803515133373643853795377175074748433985690615707024665806224395581259233526019780372160151771075013787029864822884437470759038117951855169911608675202126380929082113686268543916913161141100863566686072817962567476145732583486310421252956634340874508141120296984182577611545654462549619294679671848512248380403848020298855912253703674337009251885742452205606063806166754072019151195484951425507659536347544159898211732821607985315703531693293247139688282019703324242442783348782785299591787021487300348948309016585304546963172855650734530812678906124882257435956689462155346189903285440256261682562087911593837581417772255670574663538294182309312863056458011519303163895467525722681376599360702548130100222858596126808735551486542829211843577976196440809498591561049927000400698024498167114843729106572585047999049814922867916067861403333395580035790441527347555628369173443281930284786243312060589139323175027517755506502808716271974833235904278770794796626531853175389355339281974652422497090856394128428423469448405954121328563214083275379326307316346620612417099657706868113665497097045185614258166746733672252231475226956905205167186656267521907867598520914047003948266731966970133970895649962189673666849700863810894031554214200178293468869999337488003580347753198422312309072794859272727142289088668208387397601210653902229469389775476808965209895319528292535319412104689982485047960507714754264282742271390722491330120721777558580871887083923668527148315460674865274280455497024431291749184979712421425311299439489793831220168349900963831766102076017690820631127198396602866405327215722233959086075481409003279888290944415380548007513274566396767489430621667570605257180674148023004418994874418286322521157932116784070420353233018869453542251909172016639881861413015416832606870826247413274373029391730902093108299984969875979370078260147847058581745498324723045821317937835818772878149851045112559442075464110245753578159048798599063450037163903384507548038467557193444107769126725159227079110928062713093714189064440050644477634849799021331616801383575068550198811267451879404534958935752972821796023487945047882658373493326997021331693811017949494153240113857288832175210785418692142638375516956756274819415220169775566317214461555887261359127402035926893603081206411108467931879763117092062648837546130919002796998118362916078422659636205425142346809716865538204000104969810219790812152638242576316048365941751822708669756865824224474968968691868795944932153084311265857362943897749325934114366217238323511594105735044146334623455282058345826701441223825904628793712093125991342137687123472843440455605425574742644024809743335364668658766604200882932819862823374564146052924111532160732256220990129949535772544451580049957272201428733767799289634667783720483376404140133281318557377149353296786218311423809484478387950451148778493628384875642787257105292579040923214769077978210389128145551105788546447829231091407683408242264813729751761361504906544056764763811404189203440452275959274754968494532102884)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [571203542558079628067415975700956242262344480758511577255341627709337800490371170006497150061717619844640,3288119874385482498208415917602,4679299420636255572522055078575820764854234120317265283521265334678007306879778559959700719779825701584218025,2024940593141418256849004477016686529668133676449840928600043764794638620405296230621755058136,315254382392009682076093402418537603518305072864966140192223972160041711345844864526706792050859988380950325109041114,1236408824677089096057306278819198600232207500186248410207214709726158286552723725359806247801070460970971,16855311718504612120406422388991901584300864367650792978537233462868518960557304502987463076194270,571203542558136669054432295121437994020703278472575540859023609482351819823368580535840739743793619773408,844793385284980012388026138146281504709243822230708868398171154788102745572312419236612034289403652025001327353447723563134278841601403545906760409040398335]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 21849151779728497204529669029676507406565445866393581239591707293895854021644125879601318272574685327983285991433953146785903407325612191465742898731813511942765311422378005266362008276170003704373786339787009710022547262753433918309904786648068213612102994591813956752562115482427111862155827461090406052942506996958141936401461964367764044420700986538831844284658833010812536952988210412611370016200050985677989752209099051696975376682993519383888544105415730265342923497297565759908203418806520482917420835075462806233879654339062143648251126326979592978332357188628149765790347522843106639531758343458871164945268673157461905356953725808529234676848960686325501378436320412666204939893737518417370202689206973222203902250918776659685232730436170256334015062105404163195478495188204279663551638773414155198717208831214071264053987006151296861814901851298819138727976795107137658906824048486155298183188178410024493162688801289621828396506746448332124064558957842161394904497714333605441053494588731974792586429127302238786119089171842816132646150524897165553900102487323977210997367935652503716534231476389845390513419543573060715204714693233763546992335147189124632354637901008600259023509340310224552831871790589516680559693520534459676916936241153530779201706268015734111063379642806535583645150331491258858133793551473966738248311817835407587326176127542689401287037506776316297035081583456621965267626430151898747673279744003377793503223227167693921255158040033484974840915886702288620322299562439198628002758159759327848863151835185333786594787890780249844300585927014243755162366276272145323248923323424412974304512250607494538925696109427669413265834636485504934550589992178899826861876061770011810795870732764019343692307419757630026925632270031120652033844946816811642745695254560300404087398227855427445756359160564703964343155962605252410180104855980064319782115435259710412104699879331927140356459836549501122012637177023288229583245648981113534841281329221908588817055582538515238696471216796321519022304931721352755068853963973522736869943923609565033447900186597483616675256564554664832129761443691526305084863422975713076499923512013947872186975213454947668063830660158639439507565047425578626659544833196110046070274704156970479663220626320443940880614433238831397469525282648632460014364399822228387452804576767106100916048267227024427841033277378218859562625170162093720331332594394486211052712164654329139611850947305852548939639286972279829503084587849180378620604688122300859145310144461722499442333679372848085117810835898367783435686054381326143118797727633010269496781438881206922982836570350640411753227716858193169983808745572303299705764908252430692128673791855398632265751700117298065503463632349324688543540203684525926554830134727179255061757548053144453949120501028249916512653692900)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [63734730825571374427208290604693821843411229701608838857816453613334721085358134844278431708843957736819325511702,2572472061417274666504039016967148068220603391999660199891736793702346397726605768637599681750188268756785535111259072536,4679299420635788313114843399050149061741806675943653724160500106220386857194845085641911900794982857370085442,69726994941178792305619367902764757642677681487424166362585066788977516572616229728111575863786580062,35121170814043374350876772922371211440246336817720889879227541757541886543979094169204098227327280480319117573072005221165437,69726994941178792305619355238004997311218807034347681037345145337572943768179537912438324998288025997,4679299420635788313114843399050149061741806675943653724160500106220403190749917624179620325014758055229893076,949721497678330164068661146306306502346640180449068261453047982357490594745716599571407803983404694874604,74556815046993198241696194119559305255450973095357104078737274138446429798304817174897383143636328381343483406847]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 559889625317923865116548913968520072905490230573717847029352524667323903871620419981322211929584810401160303638499022146671845348892051112885120184887245221488084707453499907410356079055837459062552424277503983228393559707177086771244395403944842438000695180784646143484327640173193186051272387541260101272968822308368064751874568166556789912917791380355728165906723633084218528386839426888223448954709778190767307836109492890620918191508805175318053880915073525052400046196176569976837425616884360577597667170718198830632455693983994717912451992232410258155268092703794618327436223869105293307295349594770542949991050999932950910819259276269271343383589614239988804574938747589434717046346750974473243071702642652455858498803157625470358036224136013042782808071137500552840614691744285304499579825490093021698015470282336941007732425730994050508173044769789197200022882953242484659422995751766535138786428446785762795437374644057203966687363129783085175153139765769531158868135128001693888072422830633572511926107468547636056141133774629446963818787893547004896891639977528899367661520596636569649945143639596780526557546258487530224550835878191799518869392336393761161334196401777380305426080736824318750835507858006735600550874567387177671197840504491139424849403213846669859246703598387391263210856530578038164995677433922010148347877945151790500452150938520877231754705634353927936123290182773402418852150797226523784200085698118999848468209730591939019205147900033960706996687533723141868081831506218499879698382347557377059209236082788615578162547145852248199179637840192688240511199802720642738096122637718412907584123534869903021362672136237203372271236601499016225828192430736272869299817449472999614234821061165086310545147039389795876532238565536724002178139309843733274920331888512211433485635301965071248968229449374431531144613019206255223218391137929657695990368973360078606028814958727472828072840607130383818744313168271009535812302928316270653515313933553079351924330845903198275508692508336389206196585862982741749396420629170611981679704302979241712283608219494805499005651183251182531770802445508923384829354515194965780810673566387326157382635819991072392018161839209795618543389959311570572935173067446679737206024787941890463003663910955543110216926315677794362327058609744886830846522859113291440942105277528143083517208884577275725850366905087648527365544305758117206324731556725617329865146037201375324808247467165928442420679817264018095957501165635556308740985979853350196572929297045890499793462964977111155805918149817113320978251318187857293346485893481257683269870946211034784643251272456180419604361060335963177722972545476737027583426932797921766056447205320439146131918559048847319106010052091792640862638202062436865201254836529516690354400295259832)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [8511596062155614295119548985123098518370315094980666905455868831521062452570547786437022177143546,233962301257902770176578692055728696059,993840120935509542262750361063309478922276371788770044,4679299420636255572522055078635123504640801163165515670869538850649466302855473073649579808388838510670490366,4679299420636255572522055746479437300550590755231824735442807163237829032899118967351472630470206805317364479,233962301564951795799764016896077212417,37971137020589300609477045115300610,4679299420635788313114843399050149061741806675943653724160500106220397746232046908977292087308723137716267781,2562119433045346395329092510246205869563802052735032760868713958708657194884567092896909695160089511577657971417590908933843227618054,4697656369090224592445528827255259828486199112056947810468047181055271188255910851565312530183722999377668872,4697656369090224592450004918819434639314007330087699600315842791277089792918802111415506475497331333185776394,4697656369090224592450999565292231595961794814514112638655645455369233618769364311024958591323033529718254347,4697656369090224592446523656164566132818960123890156542847034335936243534766543174873339805228456132957285132,4697656369090224592445528827440533503977311657922666083261881855351024615023980293778765926494083054317972237,4679299420636255592893909361531072145306481385529985771670363947251096352921058109894022487670041737577999118,38483200975587119861358592915269089672612345465549855318049123411489687365412632720489269717450088206357657398031,4679299420636255592893909361531070335282064480285662738365557314897822902026793302457137283158069573727660816,4679299420636255617342817169027555122532909293855739185690609545996302298663880300528302448580413434869426961,4679299420636255572522056596352607154328590625197111884421731376927043487146603821997344433506709997747284754,571203542558136671043968096619572549233107321813222396133460898851399552491085943732488890937483026606867,4697656369090224592449507595583025757297589583911814214535957453215307724742941159051605320472906395031808788,571203542558136669054432295098821357497423208591972200460775400031482235504640236201637571420923401186069,571203542558136666567633861869400771183041258464678572560659182282148619377071665697179906273653773413142,69726994941178792305619367904863009858444033285968232314905050845090087087236872135991467647462124311,571203542558136669054432295121437994020703278472232243898206646189243065449247019198057487473409186179864,571203542558136671044028805022454603253093581664235311201959966521610116514306490659022945455843884247833,4697656369090224592446523656164567037444657290422933289495354716310523638438298375190246363490831194778610458,4697656369090224592447518302637386610728954574945893355855658295104574824057842484571821412198615709724551963,573444380992459056695132282246648378467223498558436242765805250894309790975822814876191128067149391833884,11585384217221089469128703721067696248490683068481648637937768570872284771233305165498854587711901383428609211095124281063626720720038688,4679299420635788313114843399153905107293326093905263857387710777513308273330650821655015392892263870054378273,314022468434725911438414522755564532367935190883249842054078884080178429340100122361473574201199416775551054524820258,529502941465026401534860915117833353438582325201815448285957978954284327414686535102825984970034314818625483365788456,4697656369090224592445528827255260733111896278586912268413354998132404376095024480679927899210500359204219689,529502791084904666620649702026354605753830243933740755321047225264492154732516840077302732826707737135646320210586412,571203542558136666567633758109736937784781545126980334811624442369017100949752737747391156784167334816558,36672904358092898409111822608214831,35038538817944593110871403668097651357582225738052584417107058954436199555972928898005888711466011567004589168490765833317169,285804709538534381779718286987096435506,41378641290188386458951187497986867,41649108597686217077317591471785556908701299338549537398678981333043656812619307845662244932072502901990292888613832928373556,6394118513020973320876641006101287921415069764090188742662215744574330722100744019637810727835266548175964238064445719847353583355943391729232751428,2795024364603355056515131473713641551972065811550640133755437214997909229961924514273076556423106520975318510472389736936160689761093,8511596062154764355209124594952961221072973792083383696485752823737639123743272970863933078481735,4697656369090224592450004918819429211559824330891039120425920509031409170888270909514067125923080962257824584,777481973821219916451103001623890732221635874977270791341241317712927973352200555136559209334913627755413806087940781452143424802573271919864653,4679299420635888449750256900722956233466967991400551500141697872604719319919205201343708139580327843871173454,210377886208024209373014863,27098259981973174065932104281598801,148887166545221548142143720676859358034,38332820853848377861036797125018821102028414942340839263554591836930975746060965439199123633462553810654342523748,571203542558136666567633676583962495709760185556307063159221354522204455063772436066442383181181570100189,2582563900555343315567357820141201349231234859471977983038559514183114581033892591991453129843425407643271915763537128417,571203542558136666567633676583962495709760185556307063159221354522204454739164750725187109018232812579827,38332820853852205650100690621259961429308209278010849055171072930765185020453543135556700088947379724374490852351]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 123403470981562982399816197190562837835003148067213524414530376755522011301719288515935195976830468790318572754907801891818734256024137666124975410228032723423049913196325372392892360365657765215616372392455829861935303206783275686982208442173828771218148555977140162703625420043850842211288114482878529242989703680670758958417176523083292275189165723642070570645905910042367059695799085236338190299209049436674836964847598089512718044025796725888210773547736247313526541359872082053402880227293469709559572092102956285963746885921340364783502085146978269678003074031306915979074777917373089005859777900308213553139147884067284427540697154848825330779268663487908294323343089299096034421942366491870357432296446238263088296495234547208532253474809957545742872030775625858113018822952860386601229333421568348409202961960828908185293986281724458681193906988878455227636832468628253863985676980241341559061530520382779900890981293862104546508006262283270643297936156097328940171818793010952095110169394017067883341693053579487630333365757770218868594428877185248727447248559770842992452933208209380316504507409273651206278674997493200614340401653192135217833764561433932124772946087575195570063110855034234730645754198452962845946092732592220830143783943154158015678308185855939999406959222353646200227801625431871045075044529050934881933888840500847292904632198394953976110403869680072084959348578966085213139478593319304405360923527176779271634142295113017695649416526784187718057890432098790667396494213392864978391422383209111526966584468229786924410652986491021832695764756464920918096396964541276697577283291182082138345271484576714388846363134557543864801171811326080317225069441214562165541649849477292386674623306679479645777614517969693283659989872881329463427721440379443905982236648620356730238340362576434295842807162012125811797503629199830256372318153505536899279846742438476128998530729325137791750333219047013374901207010476821826063063437309623963760293803976045106862760951795169944933023983847373654161121562901550764146099874891840293780272590630409323234015688013156957913656968461288409643309276411029526188817570408434924806618399222235953957299785395450874847054298346861051619596098897842926564578245605445117807152367918694228901124965623113122743998482493787851025622689077024650835080107178218433105750673173471142647181871198865393107726426643057559545665122919141089534057975755319837658767795474075550080666402719976515513389940610479913975342172811608585937923183391001516030044509405403335088940172629017719450578888486429759302319312149667262919654037334166624101172163737047949371831609649461989564056789921653127029670424144595909830955368427300178343622067393734748957570665510630436213867161484737798562119530831497204787162376308373656029109571489693110304942759705235146043701622436382418149737795462255631952893524568628824520830076537784214832800282978692493406540616475073013742303317000802505688722520430765996834401298771535594896876120529291766800198986925346426501300640331157499073)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1227449845708377879215076472633504500964832981155926375825068489300303507926148500615140201230426322349252,121314627312943091577450937958299266373642361089264,8511596062155614295119548985123075480904238630641281369934843882735075506776206655961402905308576,11585384217219849888258974864689097294033799390056060420260729493910327046261520000184554255673903898152054671385100787845588681452793254,21073691127130314067942844966981460482263718204296420336109739382509501172242418838408647750222005546652751910410075131456935,38332820853848377861167171904506218333625792802197711218782344769271695323879931889213436179664198186980281003432,113561546153,11585384217220841593311771774647991839373646303666684882341140396558834631850794232177943471714602317673591510373687120526058403584388524,69726994941178792305619354333379300121648564211235021271435344208952402580931344122880849867291340205,571203542558079628067233850492310080161945781204746872357843902068176662329094438230092385055380378594810,69726994941171829597873142347487048236313978098218183886400702595961056357345872466190566078009159165,27436395176856734369701568994072385485635150107449999601439978838881285954279795043079656091680004993907951998693666944298495]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 17394970894688240308489946276861246053323766526843915703103262649152528193048099591707858392924227197949012880508229017302759643886080680325400906092453175986997603685184544041488702418926470128802800860119879839509113411280830546612003229177010155115425592390156866901992933744845757721833906917507975752203181008157561315311181864547075100869162066479584274589151107567524995660826859199110601458014899977970314365952871899699941326419735816119456416201967743349882366512385696926547363727490831175168180890444146147013337633629113520530504969747666348067400416988602437169162533227433084016641754234954955644579803635354794083749673948360374941505921422606655287866321939443555215691279093993737420832383559501484897045863153896695211345183870760915337526092208100006023287995216902132781037830475720814543080922092348963575398281898054405017222034427754129305584566390244679807194980086843089954816767548572843474317849950895812159142135865253430541566093049732846257980630792637748059879688543721564398275953132737226714235613325639921934165382500352114560324707974278802332532025582615070826552160525299790933750207164067353700401071795776677656073813348906948370428033935856102695745271403074888703559669369441143544293066969977916282492616043277841791116485038391458957050594656224356057040159684030385269629720204686219053587708548792893739941181690671585905106928115121194186604269802593097955379322471957427238599719105128271490850580899481491249571659439038018678782366720644407294707068178232534250493806921950515257831033783637051582018593233684433711439506124678388549475476838713540006590490664566918278474962847076471734975512071366253895079321783470816571652800895509028968143844361185229800233316252580113535574449503977817190453237732957771241278383472079986330902290243033167920428620712893708889046942931677795427187871939647458409409303268245394885652515164544058281734019029946245733860106658330861303815655165775681891481682815011559249941312359825378683852472568047335465186999468728316131071822569915688833829031987606385388327432520132418162004105208478027335037024314749717781783919004787896527703505919193264456064801831144675122521373261171045645056041942670644780382211634853917640387258954135176225849577548508620127807794923926410187357295176624180487891276374890097682024826678250285525006978908655135823728833060932789493908519726314724665926473495150257923030868742717511207150156107409535754755490127848683000090585775387016865395469165153347939469114722029116528746983088514235451686475436686817213548187046563980733346014117309078694955373021870973399535121980999004177026350054784081659819840437126716722379631875254446446393762200075383232243614657199685996181109666751195832852459846313409178272595290777554509261857667861730686048656265397762485396621748053497389827525206750534086895030630241188630686481147610)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [571203542558079628065776782110613898963154608481396861797770593006695104203766542294370805873310792003116,152295843309079359998790705635902505741018564479667102947042049302054246740586088485660411805739101757,571203542558091851776154555040407077603207299228171495215894937826516372626620220397333907572242610499136,8511596062154764355209123821714727565097132451555086103048482433385826532157383462095276988280388,69726994941178792427058421126643268082251266365961831408041047579071953701612858686489789617970196037,571203542558099999920059655834411209705523611351594434569016069710790275784471670384896557939397799030342,34401264526974030852446775298764359,4679299420635788313114843399050149061741806675943653724160500106220403190748457290688158142776139581975801417,571203542558079628065776796948284805041100636019311352506878615836142906320155055664064596829049666514506,571203542558136666567633758115165686061905722986403336659398015150105932818537067033558690531219395948108,149014967221904842112231951390600376544556583717158352482981343723254718017378020089058358297224130125,46299150691058436376470556367735553847162621079084508585677342145851914648409986986985179391971367078070656806478,379282642461150710796046797764489657115956191879860294333868786858818884264485949900733776696283454945403300399394383,379282642461150710796046797764489657115956191879860294333868884977445251094996060501308626900745522023096721801850448,8000294376115927512126610941704517508399011236047462616654240586248516855138085440306338555803760527010803282,314022468434725911438481325313372384766600811809663996116664948779485006064121861496568516801858654718747628523335251,64636571177356526687091028079388989960184355800651735482982726991423789896443791573193922064273679563383373934165,1708137167256135405033147725233792208017330561501312555640842843460849422653366033089817062709798152483797040437674582651236635487832,4277165383049877088729419393078326581736111538480260245026152165067805328238092093432705316890776467071918060293247315545,1414231471828716014808565890459959941329790799600697406900347270801732592511020285838394823301844130584714413225449449640942563864154,1414231471828746273086999965950646514708335335508013749748262544048811996364147796621417880333278761178354748102880605777672001400411,571203542558132592495681089137564400960807888466876221045142530841307945036660917124326579132150224891487,620619930414066899799211868482752794207774128797132449667869877975087985247392904364269878280501023680484410833088100,38332820853852205650100675203693220051038609668338070150092711036758344946209815301671333956322893265285253541823,38332820853852205650100675203693220046515260030053022200509211744376857706053010705413936677361518280640364130254,38332820853848377861077542321547500945829981191907698579696080159950394096183504932319341929405357624260718342113,173312929573678059037718833835860455153725759962560120349752802615430875064154772656912817475017756585711243728995111361711288313,143272399136887571115925438220517107594454929879410364614734900552551388189400053791730054407519318015]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 35349154254888582128816325197048859955627326922360577331144217156904022232974849549991117795964704083452046113397349499376011275802569289578517471816004065681191196322764534859624613647388097837659977162058022584081670340664254413538791694286515126338364620063975008333614740148431448106409908182862954832271894679044333150869053977805410465307007181406879361904923354912670797155430434428631211137143883845985754203347265220964056434204218609408047936950763156171255984790456673224668697844509504283097081672300083838406020726541995089461923015747747166627085897514763180336612785614571562141134394377088590194043278580417714301482697622308894411325045604636435891392215026974330866110885989421376838893430007960606926288426179070975586260405641874729398400613571896203122248915783511437856705208857983017567865219441831190106298585274366671373187112572862947049525670830894954027470756134591546528230899959602733843170129710531545715120301384774184661648308723556327770123817292317643825749312652703135888329023669858464310712573320320749848288575999724826924868350376176475737952068185376648809730311570442756817363897577417098660860576910400832416551638115869177091229176725213567287206149582100320758753297920492266539797547690111786212050203354460860072585865102492749203955149671429925392027176985271886505851690037147899442954985507535482563190570074427441757816696020777309503514401213938762008850393399288205316874267803505384953369711491726227776452255889163280192192117791567532767514809904034009983165965473498780659377040782429765353848206878127603793305650041252869760210593349746347481669048052855076031045758741673769809786937011624157433518560659353791206216797299630905858495765777005311474474167780739088281564896058386974768909775669737848453918502277508605387186021590383251023575426946574188131142882168270860776774055111974521582545872044263462464110315703460637893435616043474223195294660945663564283480232793801591709562089050597440987032833253477128397727118665958536818313481414975786495074114108277959280610994640468024291568711093395183592138150433298414175647123568552952686308260039961543454950498561634815172826521596330533513589019189257492792761087790516752632479826224411190603805573561823629454907855771881045282628791985246127065580794624540777232623594357027523921881881335165857323915720568438217580463732719709574935059031829817259544817817223959193470246305104001285855728817268386143001962584709440324907379161414926258522712270327597509590148364172340252720848201550744473599366390290173487757335631489547339216417839637087604124746015210001404027908233867906329130832638050769425789964875059262394392444347225109761700332435005652909964929045846766033998766665133668828786004117703220801655269622586213021204134970119328592619275313974394343781566018435915654948269158581761073257634656735296158036081538181775041941095896724056261861049008)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [571203542558079628065776782110613898963154608481396861797770593006695104122686421481335539388517751828562,571203542558079628065776782122374254178771918644953547653195074520353707708156736105743548050036171583732,1039013191181001508204238747767911079723771051215220471563535453294168276818135329690301346158,2562119433045346395328190614845963506969743567322589193926943008005406769133073826599452906118987003318866556083534159504151117148527,152879637834977870275556307332489523568,314022468434725911438481223457097416014296123641703578141342670360234536543045985674511205410717641233265408004436337,571203542558079628065776782110613898963154608481396861797770593006695104122627000359449841150716025090421,571203542558079628065776782110613898963154608481396861797770593006695104122627000359449931227106619011448,334986145461851585454457205078378688889,21073691127130314068014527736286509401052357589427500673084627234567252499989079442848781660823658287514583544226328556450172,69726994941178792305619345286128234339570335150916389545803388003198785978891065744523891646253871537,314022468434755030308014551961633771441983860549623855976251101171014897732958670179384026335114405506798207797146048,2572472061417274666505405214263531414441846658764784104151008231673581610068296036727058690499277737251350477344308572664,25230267479685049231646943284084769831597373727921688147481425636039663962250261139158655955634802583102911888815240337461909677178791515444246235842072610603254960579254792703]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 3721002119744997009949097640703143583581328850577952272782528774452998536622660786291532924398631786218732178441903663316464742432814161879107786473460882654875825066035903834659253905129624710494831151618056893453825429423708434425925441817881314478333130063245536324187649983796845531519944027186485520261179043236150549123491334320028969748899764547418218701373192137637967356327108644038996671137350760464634137777602439020348833865635306714616064538450985447757127699627801325019211113669281297442002681563447484787945637562440495314942115970365228285484763603841342840311343966001874632519025874547923711467086639917087270481988463647224018090590940147035869748015242922654563277939650863631050222388425781518648621069138444204800686342180249303160310971411865092282937424924955244822088231850987190850160782873822224874193667516560715116565049983042914494915925457711476774986440364425042641929364453080401578494223132523387962744006766543544538005011212643017268267773531804607145710806332125269632057053013860992951163211142275815184642270006511122719376651513376467210361467948304250687353459049495996007870526953849282496804082194400271338992584068375075291794944559832116056184706966366585831179515050135702506083889415564847583101599407561932164635132987667194382687577040245298301428951924864905689061578346557715928924772419705585956999538480886524462360047787566421268624927861605063615744669544400490725576558126858263209504077367780633537540526128283933910142115964745446969955204074827733821085630319783378009226250251333339678956517043966309474943239129874784268930681641721068284465210165843749027523034119067988849762608571493763311426042112019902744600841373116310543239094342577759474424761276563691062575979599748354966725179083977085906573048570227144628535969402560070737280160104786443090840798752917889531344828935110861436010044567154730677199215617550246974477231383784326289278489351522286667657348731868775454855726432201856517778912354810823657541115296929425242753449275359813238523787774543951327188328759556910546447088473896473793222049128195846199979101385676066229656907889340181613333708507894077761475310826103725943308313349459136698425811149975231596791004183959331620752749358673805350185084214943306629747573063759378546727205993737615434932221899729458033606585640989008706891828215590689712591879644090995673048064825336753673104061454499866640552262069959646706798484120973093797437516378754837724873342093017633899848397834202116730038851503340356416219711431390614539049978675404195543075084191711696027235255742684084702545322284770009681156497593743419841356956150403622802857932569051014673461231831646365780138564955918403449985475483338762581360249583421181576203716264305323308619492816254956640917077828850261134262135774000681218109087051423600)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1039013191181001508204238747767911080067068012032183764672289827405826094287104557875541947099,571203542558079628065776782110613898963154608481396861797770593006695104122627000359449841135322593866463,1039013191181105260634710569473031674915068192216953292228374497404184020790159645347787420429,1039013191181001508204238747789303041242914184558601023405926888736491866594288149436783768334,8511596062154764355209123821714727565097132451555086103048482433061129707879744722864760445580067,8511596062154764355237168212421006834450161087927362892033781126584336060925726328535512225264605,38332820853851932243760077327202680894430581515618860162873390648848407061324497220550809934682343310641644811263]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 16898240478620061409613851986636502913587034773223127738608079915188136982916746789551843291971040458191279137406784095428548344434986288603818832722732564209219871840809243499171971228500214344839440779452531567406651685070030925787146639231817282086274396622305290185197315548658855585736785203630189150756586807119660573187515880337787829489822662400812620985434703940555860471349000514195773644604592955537830162372272585252680609279943012815636585806473518000745944458138436175226447991524526803248310938458457519476218942688092187765252170453412902691794420938575646960116622968914180240317827216915141769649942418061024893494616199057262368910376379839077089715375836795096211729364627903642412409385686923501843250767878375208766241765087224057861769409182637213546427128461271994743043116150945068010999013035837818932879198012910520922909426452118968616068571848399060066339059947911842784797421692995475736543081931778612875494016045739493704465654010105777667328858696472130422839158342619002765611324496579153431335948597486805401062798666210335200778738372920219206568507073204551235093567553634610081693045014914931070817653018060909078496555565699158924915310270197570957774260684551979403182833360046776500871306357901850884308092326402991182096892543132053821692932759931438093913677308637257788150942374066538344083224349305901384489466051846331279577776407863332307791598939143815882971150787782696509315600092992197076647022851480053315634067306066927546498438211355649845533460147775507784330139999355271305810669901254606788894914649582790151091153870789244454239664330820131940416781446375823869588489611413834756805641859290842164457516219937669856635949580100530981790510668348144286398638899135449192946349820888729060293155563237142128260775336154659988277271347652457325401369411467734648593469744709643005181788334653381981111850841816336259231506509287501389358036253347734787024897447291157561647854953406809717090003778655029084308825058817291102192958405144455068620175253134002538065019303176215454050798372125615915610841267517343627211047368520860134920274383529148664270910015069094645025564989531981780956839236368827758901920659946361268607728921917231441476992896962818696052759126429639084018300476057730134337674027938184131184567957805755267940185508422702333130435085394477625023977060845715793386254080597868596363289873393527470891600286382995156408221338535590114535279412942633962270644698161603298879350895198020424539695605043756344307690262164195704426489797167353778275001536835654670370463470682722830322620605913654108852384171332654499166758706112363521027105555240162895147303551370941428781182652248179534981629908020408239561089181776383502123866097130927072671960058857067269619877473602895367456)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [126832664939087098169462737764637582974093145900295467720158136383608440539544675458069567]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 64 s18 13312 (Replay.Compact.unpack 64 13312 47613661387001419103102425499536631321737700106926803059850550467814330781683806154508406056294446090743055021424348683055155486948783752753941541972802324188356771429972801266113386969526590396329620379070290051189599639156234357842276039440164073019269630396754279008302749650683620051460801886415262428265891649871802609052550189807750285)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 62419173347130281599880634213090927591005167355777078070599265849922317189128 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))) 13375
  rw [show get s19 13375 = 62419173347130281599880634213090927591005167355777078070599265849922317189128 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 62419173347130281599880634213090927591005167355777078070599265849922317189128)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b60 : f 60 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 62419173347130281599880634213090927591005167355777078070599265849922317189128 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (62419173347130281599880634213090927591005167355777078070599265849922317189128 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=73 ∨ z.val=97 ∨ z.val=99 ∨ z.val=112 ∨ z.val=120 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=182 ∨ z.val=224 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b36,b48,b49,b56,b60,b61,b62,b65,b76,b77,b86,b91,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = false := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j8.mpr trivial)
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b60 : total t p u 60 = false := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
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
  have b91 : total t p u 91 = false := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b124 : total t p u 124 = true := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b36 b48 b49 b56 b60 b61 b62 b65 b76 b77 b86 b91 b112 b113 b124 b125 b127

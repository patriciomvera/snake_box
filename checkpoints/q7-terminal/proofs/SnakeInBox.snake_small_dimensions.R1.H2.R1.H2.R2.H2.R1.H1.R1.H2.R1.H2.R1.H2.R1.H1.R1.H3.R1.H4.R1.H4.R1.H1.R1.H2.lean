import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 37933755179011) (leaf 37934560485379)))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4227333)) (.fork (leaf 4243717) (.fork (leaf 4276485) (leaf 4309253)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 4374789)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755)))) (.fork (.fork (leaf 39033266823171) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 648721082183211673325238550535) (leaf 4210951)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 22541666164741)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (leaf 40134926082057) (leaf 18143619719177)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 42334217674757)))) (.fork (.fork (leaf 42334217805837) (leaf 43431850270727)) (.fork (leaf 43432789811215) (.fork (leaf 668530540958600925356459376646) (leaf 668530539777937239348428750854)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 44535522664463) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4292879) (leaf 4309263)))) (.fork (.fork (leaf 4342031) (leaf 18143082831881)) (.fork (leaf 79716807745551) (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)))) (.fork (.fork (leaf 673463561658670717739598970888) (.fork (leaf 4227345) (leaf 4260113))) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374801) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (leaf 46732801122309)) (.fork (leaf 683387635040142859982180859908) (.fork (leaf 683387635040034771392100712452) (leaf 48933971894293))))) (.fork (.fork (.fork (leaf 64327134912533) (leaf 4243733)) (.fork (leaf 4342037) (.fork (leaf 17044108140551) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 48934106112023) (.fork (leaf 18143619768329) (leaf 48929945346057)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48930482233365) (leaf 48932092846101)) (.fork (leaf 48930482233353) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)))) (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 28, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4342041) (leaf 4374809)))) (.fork (.fork (leaf 85214231765019) (.fork (leaf 85218258296859) (leaf 85216110829595))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4292891))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (.fork (leaf 18143888236565) (leaf 33537319477275)))) (.fork (.fork (leaf 51129505521691) (leaf 51129237069845)) (.fork (leaf 703197093815532109814848192524) (.fork (leaf 4243741) (leaf 4325661))))) (.fork (.fork (.fork (leaf 18144022454287) (leaf 34636831121435)) (.fork (leaf 34636696870927) (.fork (leaf 18144022437905) (leaf 35736342749209)))) (.fork (.fork (leaf 35736342749201) (leaf 18143888220177)) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 30] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 713101823203226734181224775704) (.fork (leaf 713101823203087120943374598160) (leaf 4227361)))) (.fork (.fork (leaf 4342049) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 55528894341157)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 727958917284696619459446849542) (.fork (leaf 31339772715047) (leaf 4210983))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260135) (leaf 4358439)) (.fork (leaf 57727112241161) (.fork (leaf 57728185999397) (leaf 57727112224777)))) (.fork (.fork (leaf 57728185999369) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096))))) (.fork (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (.fork (leaf 737863646672391243276268879882) (leaf 4243755)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 28, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 4, 52] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4292907) (leaf 4358443)) (.fork (leaf 4374827) (.fork (leaf 95110776053797) (leaf 95111849812011)))) (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95111849812005) (leaf 95110776004621))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111849811981) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (.fork (leaf 4374829) (leaf 35737416605737)))) (.fork (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 35737416605713))) (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 32439284441139))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)) (.fork (leaf 31339772813363) (.fork (leaf 4210995) (leaf 762625470141591779518863147028)))) (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))))) (.fork (.fork (.fork (leaf 762606125262424593148619816980) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4325685) (leaf 4358453)))) (.fork (.fork (leaf 4374837) (leaf 30239992635415)) (.fork (leaf 100609542250535) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 767577834835439091427274276902) (leaf 35738356228151)) (.fork (leaf 4210999) (.fork (leaf 35737953558581) (leaf 31339772813353)))) (.fork (.fork (leaf 31339772813337) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 31339772715033) (leaf 35737953542185))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737953542169) (leaf 31339638497305)) (.fork (leaf 35737953443865) (.fork (leaf 66524279021593) (leaf 34638576115739)))) (.fork (.fork (leaf 34638576050203) (.fork (leaf 32439015923739) (leaf 35738222026797))) (.fork (leaf 33539064504365) (.fork (leaf 68723570860077) (leaf 35738221977645))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 33538661785629) (.fork (leaf 68723570810925) (leaf 68723570745373)))) (.fork (.fork (leaf 35738356244535) (leaf 69823350956091)) (.fork (leaf 69823350956087) (.fork (leaf 69823350956063) (leaf 70927023349823))))) (.fork (.fork (.fork (leaf 35738356260897) (leaf 35738356162593)) (.fork (leaf 35738222010401) (.fork (leaf 70922862567457) (leaf 792339658304644127970357018656)))) (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 24, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 16, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))) (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46734412161093) (leaf 42336097181701)) (.fork (leaf 46734143692805) (.fork (leaf 55531042086981) (leaf 46734412128261)))) (.fork (.fork (leaf 55530505150469) (.fork (leaf 802244386511814691661852196868) (leaf 51132995575877))) (.fork (leaf 4243781) (.fork (leaf 4342085) (leaf 4391237))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 47834057990151)))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 807196751205625974773244248070)) (.fork (leaf 44535523123271) (.fork (leaf 48934106505287) (leaf 4260167))))) (.fork (.fork (.fork (leaf 4391239) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 62129454063689) (.fork (leaf 4227401) (leaf 4260169)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4391241) (leaf 50033081294923)))) (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (.fork (leaf 4211019) (leaf 4292939))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342091) (leaf 4391243)) (.fork (leaf 51132727140421) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)))) (.fork (.fork (leaf 822053845287203943693542834188) (.fork (leaf 822053845287149898848545570828) (leaf 822053845287203943693542834244))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 4342093)) (.fork (leaf 4391245) (.fork (leaf 61028197556239) (leaf 827006209981051255051862458382)))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414))))) (.fork (.fork (.fork (leaf 62129856716879) (leaf 4211023)) (.fork (leaf 44535523156041) (.fork (leaf 62127843434573) (leaf 44535523155985)))) (.fork (.fork (leaf 62127843434569) (leaf 62127843434513)) (.fork (leaf 62127843418185) (.fork (leaf 44535388905489) (leaf 53331750395921)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62127843418129) (leaf 62127843385361)) (.fork (leaf 50033618231379) (.fork (leaf 48934106603603) (leaf 46734814781461)))) (.fork (.fork (leaf 64327672078421) (leaf 64327403610181)) (.fork (leaf 48933972254741) (.fork (leaf 117105840857173) (leaf 64327135043605))))) (.fork (.fork (.fork (leaf 117105840791621) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710)))) (.fork (.fork (leaf 846815668756404478836625522758) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 48934106603593) (leaf 48934106603545)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 34, 10] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 58, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48934106505241) (leaf 48933972287513)) (.fork (leaf 851768033450251791294591041560) (.fork (leaf 851768033450251791294591041608) (leaf 4276569)))) (.fork (.fork (leaf 4342105) (leaf 51133398212635)) (.fork (leaf 67626206978075) (.fork (leaf 52232909905947) (leaf 67626072629275))))) (.fork (.fork (.fork (leaf 53332555817037) (leaf 51133398294605)) (.fork (leaf 68725718605901) (.fork (leaf 68725987057741) (leaf 68725718556749)))) (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 861672762837928402911926845468) (.fork (leaf 4227421) (leaf 4342109)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69825364451407) (leaf 69825364418639)) (.fork (leaf 69825364353055) (.fork (leaf 4366867) (leaf 124801751228515)))) (.fork (.fork (leaf 124801751244899) (leaf 124802288148579)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 57731139264581)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 55531981545509) (leaf 881482221023039860632889884708))) (.fork (leaf 4243813) (.fork (leaf 4358501) (leaf 57731273482279))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 56631493189671)) (.fork (leaf 62129454243881) (.fork (leaf 62129454227497) (leaf 66527500738601)))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 67627415068771) (.fork (leaf 61030076801099) (leaf 61030076801067))))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 58830516477995) (.fork (leaf 69826572574827) (leaf 62129856929871)))) (.fork (.fork (leaf 69826572574823) (leaf 69826572574799)) (.fork (leaf 70927023743087) (.fork (leaf 62129856913489) (leaf 70926084153425)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 67627817787491) (.fork (leaf 64329148555315) (leaf 67627952005219)))) (.fork (.fork (leaf 68727329415221) (.fork (leaf 64329148440629) (leaf 68727329300565))) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 64328208916533))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 921101138131064978430174593076) (leaf 921101138278652443468940214356)) (.fork (leaf 4243829) (.fork (leaf 4325749) (leaf 69826975260727)))) (.fork (.fork (leaf 69826975031351) (leaf 4301323)) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 69827377979483))))) (.fork (.fork (.fork (leaf 69827377979451) (leaf 137997233135739)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 137997098901619)))) (.fork (.fork (leaf 68727732002907) (leaf 68727732002875)) (.fork (leaf 137997098901611) (.fork (leaf 137997098901595) (leaf 137997098901563)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 137997233119347) (.fork (leaf 69827243630683) (leaf 69827243630651)))) (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (.fork (leaf 70927023841403) (leaf 68727732084797))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 30] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4325757)))) (.fork (.fork (leaf 4358525) (.fork (leaf 4391293) (leaf 70927023824991))) (.fork (leaf 69827243663423) (.fork (leaf 945862961526514563876414799934) (leaf 4211071))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 70927023841393)) (.fork (leaf 70927023841345) (.fork (leaf 70927023808625) (leaf 70927023743041)))) (.fork (.fork (leaf 70926889525313) (leaf 74225961426947)) (.fork (leaf 76424984682499) (.fork (leaf 80823031193603) (leaf 89619124215811))))) (.fork (.fork (.fork (leaf 76425118900227) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 69, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 73, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 81, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 108311358775427) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (leaf 960700713901814876047806603268)) (.fork (leaf 4538757) (.fork (leaf 4571525) (leaf 78624276406403))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 82, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109411004637315)) (.fork (leaf 109412615250051) (.fork (leaf 965653078595662189055595044870) (leaf 4407687)))) (.fork (.fork (leaf 110510650499207) (.fork (leaf 110510650499205) (leaf 110512261177481))) (.fork (leaf 970605443289509498214958530568) (.fork (leaf 970595771292620742025836265480) (leaf 114912455172233))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424073) (leaf 4456841)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 95117487743109)))) (.fork (.fork (leaf 95118293082253) (leaf 112711552868493)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))))) (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 114912857825423) (.fork (leaf 131405532487823) (leaf 79724190736521)))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 116008879808643) (leaf 117108525670533)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 102814874558491)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428)) (.fork (leaf 4522397) (.fork (leaf 105014032031887) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (leaf 1025081454921766890906921844766)) (.fork (leaf 4407711) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 99517413499013) (.fork (leaf 100617059377319) (leaf 100617059360903)))) (.fork (.fork (leaf 127005875364007) (leaf 1044890913106860332580175134758)) (.fork (leaf 105015642808487) (.fork (leaf 4407719) (leaf 4456871)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4555175) (leaf 102816082665643)) (.fork (leaf 129204361732267) (.fork (leaf 97318390292525) (leaf 95119232770093)))) (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))) (.fork (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045))) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4440493) (leaf 1064700371882245078263190896686))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)))) (.fork (.fork (leaf 4407727) (leaf 4489647)) (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 97318524526737))))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 102816619602099)) (.fork (leaf 133602945179827) (.fork (leaf 102816619585587) (leaf 133602945163315)))) (.fork (.fork (leaf 101717107974323) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 121, 25] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 136905640845493) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (.fork (leaf 4571573) (leaf 101717107957911))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 75] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 135802505322675) (leaf 135801968418983)) (.fork (leaf 1084509830362486425114991837238) (.fork (leaf 1084509830362490931464203583542) (leaf 1084492905179650891422031331382)))) (.fork (.fork (leaf 106115691389111) (.fork (leaf 136905775063223) (leaf 136901614297269))) (.fork (leaf 136902151184567) (.fork (leaf 136902151184565) (leaf 136902151184553))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1089445269836591205483652775992) (leaf 141303955857593)) (.fork (leaf 4424121) (.fork (leaf 4522425) (leaf 105015911276699)))) (.fork (.fork (leaf 138001528610971) (leaf 106115557187757)) (.fork (leaf 139100906021037) (.fork (leaf 106115557138605) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 103915996946589)) (.fork (leaf 139100905971885) (.fork (leaf 139100905906333) (leaf 106115691405487)))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 106115691307167) (.fork (leaf 105015911309487) (leaf 105015642808479)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96, 84, 76, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1104319288879598739917588643902) (leaf 4407743)) (.fork (leaf 4555199) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 4424129) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271)))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808731320451) (.fork (leaf 125908377215173) (leaf 117111478853765)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 125907571875973) (leaf 1119166712108040132263515553860)) (.fork (leaf 1119166711812874212685653246020) (.fork (leaf 4424133) (leaf 4473285)))) (.fork (.fork (leaf 4506053) (leaf 4587973)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 1124119076801887445271303995462) (.fork (leaf 114912858284231) (leaf 119311441666247)))) (.fork (.fork (leaf 4407751) (leaf 114912455614661)) (.fork (leaf 110514274869385) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 114, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289)))) (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4587977) (leaf 131406606491847))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 122609439662223) (leaf 1143928535060736335292688089166)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807)))) (.fork (.fork (leaf 123709085573321) (.fork (leaf 114912858284177) (leaf 123709085573265))) (.fork (leaf 123709085556937) (.fork (leaf 132506252353737) (leaf 123709085524113))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4407763)) (.fork (leaf 4473299) (.fork (leaf 134705007206597) (leaf 1158785629363652716748094996564)))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158785629363652716749034913876)) (.fork (leaf 123709890961621) (.fork (leaf 4473301) (leaf 135804653068499))))) (.fork (.fork (.fork (leaf 135804116164695) (leaf 135804653068487)) (.fork (leaf 135804653068375) (.fork (leaf 123710025179351) (leaf 123709622509781)))) (.fork (.fork (leaf 136903762043093) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 136903762043081) (leaf 123709622493385)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 123, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 43] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136904298930389) (leaf 136903762026697)) (.fork (leaf 136904298930377) (.fork (leaf 141303956119769) (leaf 122610379350171)))) (.fork (.fork (leaf 138003542139035) (leaf 122610245066907)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 123709890978005))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 105, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139103322218715) (leaf 139103053766869)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))) (.fork (.fork (leaf 139103322218653) (.fork (leaf 139103053717661) (leaf 1178595087880760525202285363292))) (.fork (leaf 141304224555229) (.fork (leaf 4440541) (leaf 123710025195735))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123710025195727) (leaf 123710025162959)) (.fork (leaf 123710025162911) (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630)))) (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4489695) (.fork (leaf 4587999) (leaf 1188499817268446144018875940960))))) (.fork (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 133606032564323) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 128108474425541) (leaf 134705544192197)) (.fork (leaf 135805324288227) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (leaf 127008828350631) (.fork (leaf 1203352075904991068102371623014) (leaf 4456935))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 50 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835899593)) (.fork (leaf 136905372803273) (.fork (leaf 138004750229731) (leaf 139104127639725)))) (.fork (.fork (leaf 139104127590573) (leaf 139104127393965)) (.fork (leaf 131407411798191) (.fork (leaf 131407143362735) (leaf 1223161534459014884902752075886))))) (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4530727) (.fork (leaf 135806129692899) (leaf 138005287166179)))) (.fork (.fork (leaf 135805995344083) (leaf 135805995344051)) (.fork (leaf 139104933028083) (.fork (leaf 136905641320629) (leaf 139104933028069)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664330421)))) (.fork (.fork (leaf 141304224751861) (leaf 136905775538359)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1242968575345848894931856703606) (leaf 4407799)) (.fork (leaf 4588023) (.fork (leaf 141303956300021) (leaf 141303956299961)))) (.fork (.fork (leaf 136905641107641) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 92] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4497955)))) (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4588025) (.fork (leaf 139105067229307) (leaf 139105067163771))))) (.fork (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 139105067245789) (.fork (leaf 139104664527069) (leaf 139104664395965)))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4489725)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [122, 118, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [122, 110, 94] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4522493) (leaf 4555261)) (.fork (leaf 4588029) (.fork (leaf 4432411) (leaf 141304224751841)))) (.fork (.fork (leaf 141304224751809) (leaf 141304224555201)) (.fork (leaf 141303956119745) (.fork (leaf 1089541) (leaf 1105927))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015)))) (.fork (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1351717))) (.fork (leaf 1368103) (.fork (leaf 1384489) (leaf 1400875))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1531963) (.fork (leaf 1548349) (leaf 1564735)))) (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051))))) (.fork (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))) (.fork (.fork (leaf 1794139) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 28 (by decide)),⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 44 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 2007157)))) (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 98416021889041))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 24 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 99515533533201) (leaf 137998441078801)) (.fork (leaf 138000991215671) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 1204235) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 8 1 (by decide)),⟨(jointC h 4 0 11 0 (by decide)),(jointC h 4 1 11 0 (by decide))⟩⟩,⟨(jointC h 4 0 22 0 (by decide)),⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 12885426187) (leaf 12886040640)))) (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14228217940))))) (.fork (.fork (.fork (leaf 14362435670) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 9866182672) (leaf 83572547584016)))) (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 0 26 0 (by decide))⟩,⟨(jointC h 4 1 26 0 (by decide)),⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩,⟨(jointC h 4 0 38 0 (by decide)),⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 42 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩,⟨(jointC h 4 1 61 0 (by decide)),⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 11 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 16 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩,⟨(jointC h 7 0 22 0 (by decide)),⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105562780467216) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 113259361976336)))) (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 138548129792016) (.fork (leaf 10201751576) (leaf 1204259))))) :=
  ⟨⟨⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩,⟨(jointC h 7 0 32 1 (by decide)),⟨(jointC h 7 0 35 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩,⟨(jointC h 7 0 61 0 (by decide)),⟨(jointC h 8 1 11 0 (by decide)),(jointC h 8 1 16 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12215017526) (.fork (leaf 12886106176) (leaf 1204291)))) (.fork (.fork (leaf 13422977096) (.fork (leaf 13825630286) (leaf 14228283476))) (.fork (leaf 14362501206) (.fork (leaf 16912638076) (leaf 10200834072))))) :=
  ⟨⟨⟨(jointC h 8 1 22 0 (by decide)),(jointC h 8 1 25 0 (by decide))⟩,⟨(jointC h 8 1 26 0 (by decide)),⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 35 0 (by decide)),⟨(jointC h 8 1 38 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩⟩,⟨(jointC h 8 1 42 0 (by decide)),⟨(jointC h 8 1 61 0 (by decide)),(jointC h 11 0 16 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 10939990040) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 105563317338136)))) (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 116558433779736))))) (.fork (.fork (.fork (leaf 117657945423896) (leaf 138548666662936)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 12885426211) (leaf 12886237248)))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 16 1 (by decide)),(jointC h 11 0 22 0 (by decide))⟩,⟨(jointC h 11 0 25 0 (by decide)),⟨(jointC h 11 0 26 0 (by decide)),(jointC h 11 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 32 0 (by decide)),(jointC h 11 0 32 1 (by decide))⟩,⟨(jointC h 11 0 35 0 (by decide)),⟨(jointC h 11 0 38 0 (by decide)),(jointC h 11 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 11 0 42 0 (by decide)),(jointC h 11 0 61 0 (by decide))⟩,⟨(jointC h 16 0 22 0 (by decide)),⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 26 0 (by decide))⟩,⟨(jointC h 16 1 26 0 (by decide)),⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14228414548)))) (.fork (.fork (leaf 14362632278) (leaf 16912449571)) (.fork (leaf 16912769148) (.fork (leaf 98967723868206) (leaf 100067235512366))))) :=
  ⟨⟨⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩,⟨(jointC h 16 0 38 0 (by decide)),⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 1 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 42 0 (by decide)),(jointC h 16 0 61 0 (by decide))⟩,⟨(jointC h 16 1 61 0 (by decide)),⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 113261375242286)))) (.fork (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 138550143057966))) (.fork (leaf 100067638165556) (.fork (leaf 105565196386356) (leaf 13087703092))))) :=
  ⟨⟨⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩,⟨(jointC h 22 0 32 1 (by decide)),⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 41 0 (by decide)),⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩⟩,⟨(jointC h 25 0 26 0 (by decide)),⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 138550545711156)))) (.fork (.fork (leaf 105565330604086) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 113261912113206) (leaf 138550679928886))))) (.fork (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 109964048269376) (.fork (leaf 113262583201856) (leaf 116561118134336)))) (.fork (.fork (leaf 117660629778496) (leaf 138551351017536)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 41 0 (by decide)),⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩,⟨(jointC h 26 0 35 0 (by decide)),⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩,⟨(jointC h 31 0 35 0 (by decide)),⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩,⟨(jointC h 32 0 35 0 (by decide)),⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13826023502) (leaf 16912449603)) (.fork (leaf 16913031292) (.fork (leaf 113263120072776) (leaf 116561655005256)))) (.fork (.fork (leaf 117661166649416) (leaf 138551887888456)) (.fork (leaf 138552290541646) (.fork (leaf 138552693194836) (leaf 138552827412566))))) :=
  ⟨⟨⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩,⟨(jointC h 32 1 61 0 (by decide)),⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩,⟨(jointC h 38 0 61 0 (by decide)),⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2236427) (leaf 2236555)) (.fork (leaf 2301963) (.fork (leaf 2302091) (leaf 2433035)))) (.fork (.fork (leaf 2433163) (.fork (leaf 2465803) (leaf 2531339))) (.fork (leaf 2629643) (.fork (leaf 2629771) (leaf 2695179))))) :=
  ⟨⟨⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩,⟨(endpointC h 4 0 11 0 (by decide)),⟨(endpointC h 4 1 11 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 19 0 (by decide)),⟨(endpointC h 4 0 21 0 (by decide)),(endpointC h 4 0 25 0 (by decide))⟩⟩,⟨(endpointC h 4 0 31 0 (by decide)),⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2695307) (leaf 2727947)) (.fork (leaf 3022859) (.fork (leaf 3022987) (leaf 3285003)))) (.fork (.fork (leaf 3285131) (leaf 3530891)) (.fork (leaf 3580043) (.fork (leaf 3678219) (leaf 3678347))))) (.fork (.fork (.fork (leaf 3743883) (leaf 3940363)) (.fork (leaf 3940491) (.fork (leaf 4137099) (leaf 4169867)))) (.fork (.fork (leaf 18858770448) (leaf 19932512272)) (.fork (leaf 20737818640) (.fork (leaf 20872036368) (leaf 21543125008)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩,⟨(endpointC h 4 0 55 0 (by decide)),⟨(endpointC h 4 1 55 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩,⟨(endpointC h 4 1 25 1 (by decide)),⟨(endpointC h 4 0 31 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 0 47 1 (by decide))⟩,⟨(endpointC h 4 1 47 1 (by decide)),⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 4 1 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 11 0 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩,⟨(endpointC h 7 0 25 0 (by decide)),⟨(endpointC h 7 0 26 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22348431376) (leaf 23019520016)) (.fork (leaf 24764350480) (.fork (leaf 30133059600) (leaf 30669930512)))) (.fork (.fork (leaf 31475236880) (leaf 32280543248)) (.fork (leaf 33891155984) (.fork (leaf 2138259) (leaf 2236563))))) :=
  ⟨⟨⟨(endpointC h 7 0 37 0 (by decide)),(endpointC h 7 0 42 0 (by decide))⟩,⟨(endpointC h 7 0 55 0 (by decide)),⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 41 1 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩,⟨(endpointC h 7 0 59 1 (by decide)),⟨(endpointC h 8 1 1 0 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2302099) (leaf 2433171)) (.fork (leaf 2465939) (.fork (leaf 2531475) (leaf 2547859)))) (.fork (.fork (leaf 2629779) (.fork (leaf 2695315) (leaf 2728083))) (.fork (leaf 2810003) (.fork (leaf 3022995) (leaf 3121299))))) :=
  ⟨⟨⟨(endpointC h 8 1 11 0 (by decide)),(endpointC h 8 1 19 0 (by decide))⟩,⟨(endpointC h 8 1 21 0 (by decide)),⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 26 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 31 0 (by decide)),⟨(endpointC h 8 1 35 0 (by decide)),(endpointC h 8 1 37 0 (by decide))⟩⟩,⟨(endpointC h 8 1 42 0 (by decide)),⟨(endpointC h 8 1 55 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3137683) (leaf 3285139)) (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 3678355)))) (.fork (.fork (leaf 3743891) (leaf 3842195)) (.fork (leaf 3940499) (.fork (leaf 4137107) (leaf 18321965080))))) (.fork (.fork (.fork (leaf 19932577816) (leaf 20201013272)) (.fork (leaf 20737884184) (.fork (leaf 20872101912) (leaf 21543190552)))) (.fork (.fork (leaf 22348496920) (leaf 22482714648)) (.fork (leaf 23019585560) (.fork (leaf 24764416024) (leaf 25569722392)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 62 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩,⟨(endpointC h 8 1 25 1 (by decide)),⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 35 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩,⟨(endpointC h 8 1 47 1 (by decide)),⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 11 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 19 0 (by decide)),(endpointC h 11 0 21 0 (by decide))⟩,⟨(endpointC h 11 0 25 0 (by decide)),⟨(endpointC h 11 0 26 0 (by decide)),(endpointC h 11 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 37 0 (by decide)),(endpointC h 11 0 38 0 (by decide))⟩,⟨(endpointC h 11 0 42 0 (by decide)),⟨(endpointC h 11 0 55 0 (by decide)),(endpointC h 11 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25703940120) (leaf 26911899672)) (.fork (leaf 28925165592) (.fork (leaf 29327818776) (leaf 30133125144)))) (.fork (.fork (leaf 30669996056) (leaf 32280608792)) (.fork (leaf 33891221528) (.fork (leaf 34159656984) (leaf 2236451))))) :=
  ⟨⟨⟨(endpointC h 11 0 62 0 (by decide)),(endpointC h 11 0 7 1 (by decide))⟩,⟨(endpointC h 11 0 22 1 (by decide)),⟨(endpointC h 11 0 25 1 (by decide)),(endpointC h 11 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 35 1 (by decide)),(endpointC h 11 0 47 1 (by decide))⟩,⟨(endpointC h 11 0 59 1 (by decide)),⟨(endpointC h 11 0 61 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2236579) (leaf 2301987)) (.fork (leaf 2302115) (.fork (leaf 2433059) (leaf 2433187)))) (.fork (.fork (leaf 2531363) (.fork (leaf 2531491) (leaf 2629667))) (.fork (leaf 2629795) (.fork (leaf 2695203) (leaf 2695331))))) :=
  ⟨⟨⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩,⟨(endpointC h 16 1 11 0 (by decide)),⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 25 0 (by decide)),⟨(endpointC h 16 1 25 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩,⟨(endpointC h 16 1 31 0 (by decide)),⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2727971) (leaf 3022883)) (.fork (leaf 3023011) (.fork (leaf 3137699) (leaf 3285027)))) (.fork (.fork (leaf 3285155) (leaf 3530915)) (.fork (leaf 3580067) (.fork (leaf 3678243) (leaf 3678371))))) (.fork (.fork (.fork (leaf 3743907) (leaf 3940515)) (.fork (leaf 4137123) (.fork (leaf 4169891) (leaf 17516838958)))) (.fork (.fork (leaf 18322145326) (leaf 18859016238)) (.fork (leaf 19932758062) (.fork (leaf 20201193518) (leaf 20738064430)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩,⟨(endpointC h 16 1 55 0 (by decide)),⟨(endpointC h 16 1 62 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩,⟨(endpointC h 16 1 25 1 (by decide)),⟨(endpointC h 16 0 31 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩,⟨(endpointC h 16 1 59 1 (by decide)),⟨(endpointC h 16 1 61 1 (by decide)),(endpointC h 22 0 1 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 11 0 (by decide))⟩,⟨(endpointC h 22 0 19 0 (by decide)),⟨(endpointC h 22 0 21 0 (by decide)),(endpointC h 22 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543370798) (leaf 22080241710)) (.fork (leaf 22348677166) (.fork (leaf 23019765806) (leaf 24764596270)))) (.fork (.fork (leaf 25569902638) (leaf 26912079918)) (.fork (leaf 29327999022) (.fork (leaf 30133305390) (leaf 30670176302))))) :=
  ⟨⟨⟨(endpointC h 22 0 31 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩,⟨(endpointC h 22 0 37 0 (by decide)),⟨(endpointC h 22 0 42 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩,⟨(endpointC h 22 0 25 1 (by decide)),⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32280789038) (leaf 33891401774)) (.fork (leaf 18322194484) (.fork (leaf 19932807220) (leaf 20872331316)))) (.fork (.fork (leaf 21543419956) (.fork (leaf 22080290868) (leaf 22348726324))) (.fork (leaf 24764645428) (.fork (leaf 25569951796) (leaf 25704169524))))) :=
  ⟨⟨⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩,⟨(endpointC h 25 0 7 0 (by decide)),⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 26 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 31 0 (by decide)),⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 37 0 (by decide))⟩⟩,⟨(endpointC h 25 0 55 0 (by decide)),⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912129076) (leaf 28925394996)) (.fork (leaf 30133354548) (.fork (leaf 30670225460) (leaf 31072878644)))) (.fork (.fork (leaf 32280838196) (leaf 33891450932)) (.fork (leaf 18322210870) (.fork (leaf 19932823606) (leaf 21543436342))))) (.fork (.fork (.fork (leaf 22080307254) (leaf 22348742710)) (.fork (leaf 24764661814) (.fork (leaf 25704185910) (leaf 26912145462)))) (.fork (.fork (leaf 28925411382) (leaf 30133370934)) (.fork (leaf 30670241846) (.fork (leaf 32280854582) (leaf 33891467318)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 7 1 (by decide)),(endpointC h 25 0 22 1 (by decide))⟩,⟨(endpointC h 25 0 31 1 (by decide)),⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩,⟨(endpointC h 26 0 7 0 (by decide)),⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 35 0 (by decide)),(endpointC h 26 0 37 0 (by decide))⟩,⟨(endpointC h 26 0 55 0 (by decide)),⟨(endpointC h 26 0 62 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 22 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩,⟨(endpointC h 26 0 35 1 (by decide)),⟨(endpointC h 26 0 47 1 (by decide)),(endpointC h 26 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 17516986432) (leaf 18322292800)) (.fork (leaf 18859163712) (.fork (leaf 19932905536) (leaf 21543518272)))) (.fork (.fork (leaf 22080389184) (leaf 22348824640)) (.fork (leaf 22483042368) (.fork (leaf 23019913280) (leaf 24764743744))))) :=
  ⟨⟨⟨(endpointC h 31 0 1 0 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩,⟨(endpointC h 31 0 11 0 (by decide)),⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 37 0 (by decide))⟩,⟨(endpointC h 31 0 38 0 (by decide)),⟨(endpointC h 31 0 42 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912227392) (leaf 30133452864)) (.fork (leaf 30670323776) (.fork (leaf 31072976960) (leaf 32280936512)))) (.fork (.fork (leaf 33891549248) (.fork (leaf 2236483) (leaf 2236611))) (.fork (leaf 2302019) (.fork (leaf 2433091) (leaf 2433219))))) :=
  ⟨⟨⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩,⟨(endpointC h 31 0 35 1 (by decide)),⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 59 1 (by decide)),⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩⟩,⟨(endpointC h 32 0 11 0 (by decide)),⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2531395) (leaf 2629699)) (.fork (leaf 2629827) (.fork (leaf 2695235) (leaf 2695363)))) (.fork (.fork (leaf 2728003) (leaf 2744387)) (.fork (leaf 3022915) (.fork (leaf 3023043) (leaf 3285059))))) (.fork (.fork (.fork (leaf 3285187) (leaf 3530947)) (.fork (leaf 3580099) (.fork (leaf 3678275) (leaf 3678403)))) (.fork (.fork (leaf 3743939) (leaf 3940419)) (.fork (leaf 3940547) (.fork (leaf 4137155) (leaf 4169923)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 1 31 0 (by decide)),⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 1 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩,⟨(endpointC h 32 0 55 0 (by decide)),⟨(endpointC h 32 1 55 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩,⟨(endpointC h 32 1 25 1 (by decide)),⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 0 47 1 (by decide))⟩,⟨(endpointC h 32 1 47 1 (by decide)),⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 32 1 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322358344) (leaf 18859229256)) (.fork (leaf 19932971080) (.fork (leaf 20738277448) (leaf 20872495176)))) (.fork (.fork (leaf 21543583816) (leaf 22080454728)) (.fork (leaf 24764809288) (.fork (leaf 26912292936) (leaf 28925558856))))) :=
  ⟨⟨⟨(endpointC h 35 0 7 0 (by decide)),(endpointC h 35 0 11 0 (by decide))⟩,⟨(endpointC h 35 0 19 0 (by decide)),⟨(endpointC h 35 0 25 0 (by decide)),(endpointC h 35 0 26 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 35 0 (by decide))⟩,⟨(endpointC h 35 0 55 0 (by decide)),⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29328212040) (leaf 30133518408)) (.fork (leaf 31475695688) (.fork (leaf 32281002056) (leaf 33891614792)))) (.fork (.fork (leaf 18322407502) (.fork (leaf 19933020238) (leaf 20201455694))) (.fork (leaf 21543632974) (.fork (leaf 22080503886) (leaf 22348939342))))) :=
  ⟨⟨⟨(endpointC h 35 0 25 1 (by decide)),(endpointC h 35 0 31 1 (by decide))⟩,⟨(endpointC h 35 0 41 1 (by decide)),⟨(endpointC h 35 0 47 1 (by decide)),(endpointC h 35 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 7 0 (by decide)),⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 21 0 (by decide))⟩⟩,⟨(endpointC h 38 0 31 0 (by decide)),⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24764858446) (leaf 25570164814)) (.fork (leaf 26912342094) (.fork (leaf 28925608014) (leaf 29328261198)))) (.fork (.fork (leaf 30133567566) (leaf 30670438478)) (.fork (leaf 32281051214) (.fork (leaf 33891663950) (leaf 18322456660))))) (.fork (.fork (.fork (leaf 19933069396) (leaf 21543682132)) (.fork (leaf 22080553044) (.fork (leaf 22348988500) (leaf 24764907604)))) (.fork (.fork (leaf 25570213972) (leaf 26912391252)) (.fork (leaf 30133616724) (.fork (leaf 32281100372) (leaf 19933085782)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩,⟨(endpointC h 38 0 7 1 (by decide)),⟨(endpointC h 38 0 22 1 (by decide)),(endpointC h 38 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 35 1 (by decide))⟩,⟨(endpointC h 38 0 47 1 (by decide)),⟨(endpointC h 38 0 59 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩,⟨(endpointC h 41 0 35 0 (by decide)),⟨(endpointC h 41 0 37 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 61 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩,⟨(endpointC h 41 0 31 1 (by decide)),⟨(endpointC h 41 0 47 1 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543698518) (leaf 22080569430)) (.fork (leaf 26912407638) (.fork (leaf 30133633110) (leaf 17517478012)))) (.fork (.fork (leaf 18322784380) (leaf 18859655292)) (.fork (leaf 19933397116) (.fork (leaf 20201832572) (leaf 20738703484))))) :=
  ⟨⟨⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 35 0 (by decide))⟩,⟨(endpointC h 42 0 7 1 (by decide)),⟨(endpointC h 42 0 31 1 (by decide)),(endpointC h 61 0 1 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 11 0 (by decide))⟩,⟨(endpointC h 61 0 19 0 (by decide)),⟨(endpointC h 61 0 21 0 (by decide)),(endpointC h 61 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21544009852) (leaf 22349316220)) (.fork (leaf 22483533948) (.fork (leaf 24765235324) (leaf 26912718972)))) (.fork (.fork (leaf 28925984892) (.fork (leaf 29328638076) (leaf 30133944444))) (.fork (leaf 30670815356) (.fork (leaf 32281428092) (leaf 33892040828))))) :=
  ⟨⟨⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 37 0 (by decide))⟩,⟨(endpointC h 61 0 38 0 (by decide)),⟨(endpointC h 61 0 55 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 22 1 (by decide)),⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩⟩,⟨(endpointC h 61 0 35 1 (by decide)),⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 37933755179011) (leaf 37934560485379)))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4227333)) (.fork (leaf 4243717) (.fork (leaf 4276485) (leaf 4309253)))))) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 4374789)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755)))) (.fork (.fork (leaf 39033266823171) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 648721082183211673325238550535) (leaf 4210951)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 22541666164741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (leaf 40134926082057) (leaf 18143619719177)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 42334217674757)))) (.fork (.fork (leaf 42334217805837) (leaf 43431850270727)) (.fork (leaf 43432789811215) (.fork (leaf 668530540958600925356459376646) (leaf 668530539777937239348428750854)))))) (.fork (.fork (.fork (.fork (leaf 44535522664463) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4292879) (leaf 4309263)))) (.fork (.fork (leaf 4342031) (leaf 18143082831881)) (.fork (leaf 79716807745551) (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976))))) (.fork (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)))) (.fork (.fork (leaf 673463561658670717739598970888) (.fork (leaf 4227345) (leaf 4260113))) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4374801) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (leaf 46732801122309)) (.fork (leaf 683387635040142859982180859908) (.fork (leaf 683387635040034771392100712452) (leaf 48933971894293))))) (.fork (.fork (.fork (leaf 64327134912533) (leaf 4243733)) (.fork (leaf 4342037) (.fork (leaf 17044108140551) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 48934106112023) (.fork (leaf 18143619768329) (leaf 48929945346057)))))) (.fork (.fork (.fork (.fork (leaf 48930482233365) (leaf 48932092846101)) (.fork (leaf 48930482233353) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)))) (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (.fork (leaf 693292363247137775041065943048) (leaf 35737953378329))))) (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4342041) (leaf 4374809)))) (.fork (.fork (leaf 85214231765019) (.fork (leaf 85218258296859) (leaf 85216110829595))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4292891))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (.fork (leaf 18143888236565) (leaf 33537319477275)))) (.fork (.fork (leaf 51129505521691) (leaf 51129237069845)) (.fork (leaf 703197093815532109814848192524) (.fork (leaf 4243741) (leaf 4325661))))) (.fork (.fork (.fork (leaf 18144022454287) (leaf 34636831121435)) (.fork (leaf 34636696870927) (.fork (leaf 18144022437905) (leaf 35736342749209)))) (.fork (.fork (leaf 35736342749201) (leaf 18143888220177)) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049)))))) (.fork (.fork (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 713101823203226734181224775704) (.fork (leaf 713101823203087120943374598160) (leaf 4227361)))) (.fork (.fork (leaf 4342049) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 55528894341157)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 727958917284696619459446849542) (.fork (leaf 31339772715047) (leaf 4210983))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260135) (leaf 4358439)) (.fork (leaf 57727112241161) (.fork (leaf 57728185999397) (leaf 57727112224777)))) (.fork (.fork (leaf 57728185999369) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096))))) (.fork (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4374825) (.fork (leaf 737863646672391243276268879882) (leaf 4243755)))))) (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4358443)) (.fork (leaf 4374827) (.fork (leaf 95110776053797) (leaf 95111849812011)))) (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95111849812005) (leaf 95110776004621))))) (.fork (.fork (.fork (leaf 95111849811981) (leaf 742796666782183246296282071052)) (.fork (leaf 4243757) (.fork (leaf 4374829) (leaf 35737416605737)))) (.fork (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 35737416605713))) (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 32439284441139))))))) (.fork (.fork (.fork (.fork (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)) (.fork (leaf 31339772813363) (.fork (leaf 4210995) (leaf 762625470141591779518863147028)))) (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))))) (.fork (.fork (.fork (leaf 762606125262424593148619816980) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4325685) (leaf 4358453)))) (.fork (.fork (leaf 4374837) (leaf 30239992635415)) (.fork (leaf 100609542250535) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)))))) (.fork (.fork (.fork (.fork (leaf 767577834835439091427274276902) (leaf 35738356228151)) (.fork (leaf 4210999) (.fork (leaf 35737953558581) (leaf 31339772813353)))) (.fork (.fork (leaf 31339772813337) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 31339772715033) (leaf 35737953542185))))) (.fork (.fork (.fork (leaf 35737953542169) (leaf 31339638497305)) (.fork (leaf 35737953443865) (.fork (leaf 66524279021593) (leaf 34638576115739)))) (.fork (.fork (leaf 34638576050203) (.fork (leaf 32439015923739) (leaf 35738222026797))) (.fork (leaf 33539064504365) (.fork (leaf 68723570860077) (leaf 35738221977645)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 33538661785629) (.fork (leaf 68723570810925) (leaf 68723570745373)))) (.fork (.fork (leaf 35738356244535) (leaf 69823350956091)) (.fork (leaf 69823350956087) (.fork (leaf 69823350956063) (leaf 70927023349823))))) (.fork (.fork (.fork (leaf 35738356260897) (leaf 35738356162593)) (.fork (leaf 35738222010401) (.fork (leaf 70922862567457) (leaf 792339658304644127970357018656)))) (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)))))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))) (.fork (.fork (leaf 4374849) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 46734412161093) (leaf 42336097181701)) (.fork (leaf 46734143692805) (.fork (leaf 55531042086981) (leaf 46734412128261)))) (.fork (.fork (leaf 55530505150469) (.fork (leaf 802244386511814691661852196868) (leaf 51132995575877))) (.fork (leaf 4243781) (.fork (leaf 4342085) (leaf 4391237))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 47834057990151)))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 807196751205625974773244248070)) (.fork (leaf 44535523123271) (.fork (leaf 48934106505287) (leaf 4260167))))) (.fork (.fork (.fork (leaf 4391239) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 62129454063689) (.fork (leaf 4227401) (leaf 4260169)))))) (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4391241) (leaf 50033081294923)))) (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (.fork (leaf 4211019) (leaf 4292939))))) (.fork (.fork (.fork (leaf 4342091) (leaf 4391243)) (.fork (leaf 51132727140421) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)))) (.fork (.fork (leaf 822053845287203943693542834188) (.fork (leaf 822053845287149898848545570828) (leaf 822053845287203943693542834244))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 4342093)) (.fork (leaf 4391245) (.fork (leaf 61028197556239) (leaf 827006209981051255051862458382)))) (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414))))) (.fork (.fork (.fork (leaf 62129856716879) (leaf 4211023)) (.fork (leaf 44535523156041) (.fork (leaf 62127843434573) (leaf 44535523155985)))) (.fork (.fork (leaf 62127843434569) (leaf 62127843434513)) (.fork (leaf 62127843418185) (.fork (leaf 44535388905489) (leaf 53331750395921)))))) (.fork (.fork (.fork (.fork (leaf 62127843418129) (leaf 62127843385361)) (.fork (leaf 50033618231379) (.fork (leaf 48934106603603) (leaf 46734814781461)))) (.fork (.fork (leaf 64327672078421) (leaf 64327403610181)) (.fork (leaf 48933972254741) (.fork (leaf 117105840857173) (leaf 64327135043605))))) (.fork (.fork (.fork (leaf 117105840791621) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710)))) (.fork (.fork (leaf 846815668756404478836625522758) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 48934106603593) (leaf 48934106603545))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48934106505241) (leaf 48933972287513)) (.fork (leaf 851768033450251791294591041560) (.fork (leaf 851768033450251791294591041608) (leaf 4276569)))) (.fork (.fork (leaf 4342105) (leaf 51133398212635)) (.fork (leaf 67626206978075) (.fork (leaf 52232909905947) (leaf 67626072629275))))) (.fork (.fork (.fork (leaf 53332555817037) (leaf 51133398294605)) (.fork (leaf 68725718605901) (.fork (leaf 68725987057741) (leaf 68725718556749)))) (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 861672762837928402911926845468) (.fork (leaf 4227421) (leaf 4342109)))))) (.fork (.fork (.fork (.fork (leaf 69825364451407) (leaf 69825364418639)) (.fork (leaf 69825364353055) (.fork (leaf 4366867) (leaf 124801751228515)))) (.fork (.fork (leaf 124801751244899) (leaf 124802288148579)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 57731139264581)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 55531981545509) (leaf 881482221023039860632889884708))) (.fork (leaf 4243813) (.fork (leaf 4358501) (leaf 57731273482279)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 56631493189671)) (.fork (leaf 62129454243881) (.fork (leaf 62129454227497) (leaf 66527500738601)))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 67627415068771) (.fork (leaf 61030076801099) (leaf 61030076801067))))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 58830516477995) (.fork (leaf 69826572574827) (leaf 62129856929871)))) (.fork (.fork (leaf 69826572574823) (leaf 69826572574799)) (.fork (leaf 70927023743087) (.fork (leaf 62129856913489) (leaf 70926084153425)))))) (.fork (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)))) (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 67627817787491) (.fork (leaf 64329148555315) (leaf 67627952005219)))) (.fork (.fork (leaf 68727329415221) (.fork (leaf 64329148440629) (leaf 68727329300565))) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 64328208916533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 921101138131064978430174593076) (leaf 921101138278652443468940214356)) (.fork (leaf 4243829) (.fork (leaf 4325749) (leaf 69826975260727)))) (.fork (.fork (leaf 69826975031351) (leaf 4301323)) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 69827377979483))))) (.fork (.fork (.fork (leaf 69827377979451) (leaf 137997233135739)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 137997098901619)))) (.fork (.fork (leaf 68727732002907) (leaf 68727732002875)) (.fork (leaf 137997098901611) (.fork (leaf 137997098901595) (leaf 137997098901563)))))) (.fork (.fork (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 137997233119347) (.fork (leaf 69827243630683) (leaf 69827243630651)))) (.fork (.fork (leaf 137997233119339) (leaf 137997233119323)) (.fork (leaf 137997233119291) (.fork (leaf 70927023841403) (leaf 68727732084797))))) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4325757)))) (.fork (.fork (leaf 4358525) (.fork (leaf 4391293) (leaf 70927023824991))) (.fork (leaf 69827243663423) (.fork (leaf 945862961526514563876414799934) (leaf 4211071))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 70927023841393)) (.fork (leaf 70927023841345) (.fork (leaf 70927023808625) (leaf 70927023743041)))) (.fork (.fork (leaf 70926889525313) (leaf 74225961426947)) (.fork (leaf 76424984682499) (.fork (leaf 80823031193603) (leaf 89619124215811))))) (.fork (.fork (.fork (leaf 76425118900227) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523)))))) (.fork (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 108311358775427) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (leaf 960700713901814876047806603268)) (.fork (leaf 4538757) (.fork (leaf 4571525) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109411004637315)) (.fork (leaf 109412615250051) (.fork (leaf 965653078595662189055595044870) (leaf 4407687)))) (.fork (.fork (leaf 110510650499207) (.fork (leaf 110510650499205) (leaf 110512261177481))) (.fork (leaf 970605443289509498214958530568) (.fork (leaf 970595771292620742025836265480) (leaf 114912455172233))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424073) (leaf 4456841)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 95117487743109)))) (.fork (.fork (leaf 95118293082253) (leaf 112711552868493)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))))) (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 114912857825423) (.fork (leaf 131405532487823) (leaf 79724190736521)))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)))))) (.fork (.fork (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (leaf 4571537)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 117108525670533)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 102814874558491)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428)) (.fork (leaf 4522397) (.fork (leaf 105014032031887) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (leaf 1025081454921766890906921844766)) (.fork (leaf 4407711) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 99517413499013) (.fork (leaf 100617059377319) (leaf 100617059360903)))) (.fork (.fork (leaf 127005875364007) (leaf 1044890913106860332580175134758)) (.fork (leaf 105015642808487) (.fork (leaf 4407719) (leaf 4456871)))))) (.fork (.fork (.fork (.fork (leaf 4555175) (leaf 102816082665643)) (.fork (leaf 129204361732267) (.fork (leaf 97318390292525) (leaf 95119232770093)))) (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021))))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))) (.fork (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045))) (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4440493) (leaf 1064700371882245078263190896686))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)))) (.fork (.fork (leaf 4407727) (leaf 4489647)) (.fork (leaf 97318524526761) (.fork (leaf 106114751783085) (leaf 97318524526737))))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 102816619602099)) (.fork (leaf 133602945179827) (.fork (leaf 102816619585587) (leaf 133602945163315)))) (.fork (.fork (leaf 101717107974323) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)))))) (.fork (.fork (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 136905640845493) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (.fork (leaf 4571573) (leaf 101717107957911))))) (.fork (.fork (.fork (leaf 135802505322675) (leaf 135801968418983)) (.fork (leaf 1084509830362486425114991837238) (.fork (leaf 1084509830362490931464203583542) (leaf 1084492905179650891422031331382)))) (.fork (.fork (leaf 106115691389111) (.fork (leaf 136905775063223) (leaf 136901614297269))) (.fork (leaf 136902151184567) (.fork (leaf 136902151184565) (leaf 136902151184553))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1089445269836591205483652775992) (leaf 141303955857593)) (.fork (leaf 4424121) (.fork (leaf 4522425) (leaf 105015911276699)))) (.fork (.fork (leaf 138001528610971) (leaf 106115557187757)) (.fork (leaf 139100906021037) (.fork (leaf 106115557138605) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 103915996946589)) (.fork (leaf 139100905971885) (.fork (leaf 139100905906333) (leaf 106115691405487)))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 106115691307167) (.fork (leaf 105015911309487) (leaf 105015642808479)))))) (.fork (.fork (.fork (.fork (leaf 1104319288879598739917588643902) (leaf 4407743)) (.fork (leaf 4555199) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 4424129) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271)))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808731320451) (.fork (leaf 125908377215173) (leaf 117111478853765))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125907571875973) (leaf 1119166712108040132263515553860)) (.fork (leaf 1119166711812874212685653246020) (.fork (leaf 4424133) (leaf 4473285)))) (.fork (.fork (leaf 4506053) (leaf 4587973)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 1124119076801887445271303995462) (.fork (leaf 114912858284231) (leaf 119311441666247)))) (.fork (.fork (leaf 4407751) (leaf 114912455614661)) (.fork (leaf 110514274869385) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)))))) (.fork (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289)))) (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4587977) (leaf 131406606491847))))) (.fork (.fork (.fork (leaf 122609439662223) (leaf 1143928535060736335292688089166)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 1143928535577249675705230868558) (leaf 123710025113807)))) (.fork (.fork (leaf 123709085573321) (.fork (leaf 114912858284177) (leaf 123709085573265))) (.fork (leaf 123709085556937) (.fork (leaf 132506252353737) (leaf 123709085524113)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4407763)) (.fork (leaf 4473299) (.fork (leaf 134705007206597) (leaf 1158785629363652716748094996564)))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158785629363652716749034913876)) (.fork (leaf 123709890961621) (.fork (leaf 4473301) (leaf 135804653068499))))) (.fork (.fork (.fork (leaf 135804116164695) (leaf 135804653068487)) (.fork (leaf 135804653068375) (.fork (leaf 123710025179351) (leaf 123709622509781)))) (.fork (.fork (leaf 136903762043093) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 136903762043081) (leaf 123709622493385)))))) (.fork (.fork (.fork (.fork (leaf 136904298930389) (leaf 136903762026697)) (.fork (leaf 136904298930377) (.fork (leaf 141303956119769) (leaf 122610379350171)))) (.fork (.fork (leaf 138003542139035) (leaf 122610245066907)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 123709890978005))))) (.fork (.fork (.fork (leaf 139103322218715) (leaf 139103053766869)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))) (.fork (.fork (leaf 139103322218653) (.fork (leaf 139103053717661) (leaf 1178595087880760525202285363292))) (.fork (leaf 141304224555229) (.fork (leaf 4440541) (leaf 123710025195735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123710025195727) (leaf 123710025162959)) (.fork (leaf 123710025162911) (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630)))) (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4489695) (.fork (leaf 4587999) (leaf 1188499817268446144018875940960))))) (.fork (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))))) (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 133606032564323) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4588003))))) (.fork (.fork (.fork (leaf 128108474425541) (leaf 134705544192197)) (.fork (leaf 135805324288227) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (leaf 127008828350631) (.fork (leaf 1203352075904991068102371623014) (leaf 4456935))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835899593)) (.fork (leaf 136905372803273) (.fork (leaf 138004750229731) (leaf 139104127639725)))) (.fork (.fork (leaf 139104127590573) (leaf 139104127393965)) (.fork (leaf 131407411798191) (.fork (leaf 131407143362735) (leaf 1223161534459014884902752075886))))) (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4530727) (.fork (leaf 135806129692899) (leaf 138005287166179)))) (.fork (.fork (leaf 135805995344083) (leaf 135805995344051)) (.fork (leaf 139104933028083) (.fork (leaf 136905641320629) (leaf 139104933028069)))))) (.fork (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664330421)))) (.fork (.fork (leaf 141304224751861) (leaf 136905775538359)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))))) (.fork (.fork (.fork (leaf 1242968575345848894931856703606) (leaf 4407799)) (.fork (leaf 4588023) (.fork (leaf 141303956300021) (leaf 141303956299961)))) (.fork (.fork (leaf 136905641107641) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4497955)))) (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4588025) (.fork (leaf 139105067229307) (leaf 139105067163771))))) (.fork (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 139105067245789) (.fork (leaf 139104664527069) (leaf 139104664395965)))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4489725)))))) (.fork (.fork (.fork (.fork (leaf 4522493) (leaf 4555261)) (.fork (leaf 4588029) (.fork (leaf 4432411) (leaf 141304224751841)))) (.fork (.fork (leaf 141304224751809) (leaf 141304224555201)) (.fork (leaf 141303956119745) (.fork (leaf 1089541) (leaf 1105927))))) (.fork (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015)))) (.fork (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1351717))) (.fork (leaf 1368103) (.fork (leaf 1384489) (leaf 1400875)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1531963) (.fork (leaf 1548349) (leaf 1564735)))) (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051))))) (.fork (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))) (.fork (.fork (leaf 1794139) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069)))))) (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 2007157)))) (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 98416021889041))))) (.fork (.fork (.fork (leaf 99515533533201) (leaf 137998441078801)) (.fork (leaf 138000991215671) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 1204235) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 12885426187) (leaf 12886040640)))) (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14228217940))))) (.fork (.fork (.fork (leaf 14362435670) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 9866182672) (leaf 83572547584016)))) (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416)))))) (.fork (.fork (.fork (.fork (leaf 105562780467216) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 113259361976336)))) (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 138548129792016) (.fork (leaf 10201751576) (leaf 1204259))))) (.fork (.fork (.fork (leaf 11678146606) (leaf 12080799796)) (.fork (leaf 12215017526) (.fork (leaf 12886106176) (leaf 1204291)))) (.fork (.fork (leaf 13422977096) (.fork (leaf 13825630286) (leaf 14228283476))) (.fork (leaf 14362501206) (.fork (leaf 16912638076) (leaf 10200834072)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10939990040) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 105563317338136)))) (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 116558433779736))))) (.fork (.fork (.fork (leaf 117657945423896) (leaf 138548666662936)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 12885426211) (leaf 12886237248)))))) (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14228414548)))) (.fork (.fork (leaf 14362632278) (leaf 16912449571)) (.fork (leaf 16912769148) (.fork (leaf 98967723868206) (leaf 100067235512366))))) (.fork (.fork (.fork (leaf 105564793733166) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 113261375242286)))) (.fork (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 138550143057966))) (.fork (leaf 100067638165556) (.fork (leaf 105565196386356) (leaf 13087703092))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109963242962996) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 138550545711156)))) (.fork (.fork (leaf 105565330604086) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 113261912113206) (leaf 138550679928886))))) (.fork (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 109964048269376) (.fork (leaf 113262583201856) (leaf 116561118134336)))) (.fork (.fork (leaf 117660629778496) (leaf 138551351017536)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027)))))) (.fork (.fork (.fork (.fork (leaf 13826023502) (leaf 16912449603)) (.fork (leaf 16913031292) (.fork (leaf 113263120072776) (leaf 116561655005256)))) (.fork (.fork (leaf 117661166649416) (leaf 138551887888456)) (.fork (leaf 138552290541646) (.fork (leaf 138552693194836) (leaf 138552827412566))))) (.fork (.fork (.fork (leaf 2236427) (leaf 2236555)) (.fork (leaf 2301963) (.fork (leaf 2302091) (leaf 2433035)))) (.fork (.fork (leaf 2433163) (.fork (leaf 2465803) (leaf 2531339))) (.fork (leaf 2629643) (.fork (leaf 2629771) (leaf 2695179)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2695307) (leaf 2727947)) (.fork (leaf 3022859) (.fork (leaf 3022987) (leaf 3285003)))) (.fork (.fork (leaf 3285131) (leaf 3530891)) (.fork (leaf 3580043) (.fork (leaf 3678219) (leaf 3678347))))) (.fork (.fork (.fork (leaf 3743883) (leaf 3940363)) (.fork (leaf 3940491) (.fork (leaf 4137099) (leaf 4169867)))) (.fork (.fork (leaf 18858770448) (leaf 19932512272)) (.fork (leaf 20737818640) (.fork (leaf 20872036368) (leaf 21543125008)))))) (.fork (.fork (.fork (.fork (leaf 22348431376) (leaf 23019520016)) (.fork (leaf 24764350480) (.fork (leaf 30133059600) (leaf 30669930512)))) (.fork (.fork (leaf 31475236880) (leaf 32280543248)) (.fork (leaf 33891155984) (.fork (leaf 2138259) (leaf 2236563))))) (.fork (.fork (.fork (leaf 2302099) (leaf 2433171)) (.fork (leaf 2465939) (.fork (leaf 2531475) (leaf 2547859)))) (.fork (.fork (leaf 2629779) (.fork (leaf 2695315) (leaf 2728083))) (.fork (leaf 2810003) (.fork (leaf 3022995) (leaf 3121299))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3137683) (leaf 3285139)) (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 3678355)))) (.fork (.fork (leaf 3743891) (leaf 3842195)) (.fork (leaf 3940499) (.fork (leaf 4137107) (leaf 18321965080))))) (.fork (.fork (.fork (leaf 19932577816) (leaf 20201013272)) (.fork (leaf 20737884184) (.fork (leaf 20872101912) (leaf 21543190552)))) (.fork (.fork (leaf 22348496920) (leaf 22482714648)) (.fork (leaf 23019585560) (.fork (leaf 24764416024) (leaf 25569722392)))))) (.fork (.fork (.fork (.fork (leaf 25703940120) (leaf 26911899672)) (.fork (leaf 28925165592) (.fork (leaf 29327818776) (leaf 30133125144)))) (.fork (.fork (leaf 30669996056) (leaf 32280608792)) (.fork (leaf 33891221528) (.fork (leaf 34159656984) (leaf 2236451))))) (.fork (.fork (.fork (leaf 2236579) (leaf 2301987)) (.fork (leaf 2302115) (.fork (leaf 2433059) (leaf 2433187)))) (.fork (.fork (leaf 2531363) (.fork (leaf 2531491) (leaf 2629667))) (.fork (leaf 2629795) (.fork (leaf 2695203) (leaf 2695331))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2727971) (leaf 3022883)) (.fork (leaf 3023011) (.fork (leaf 3137699) (leaf 3285027)))) (.fork (.fork (leaf 3285155) (leaf 3530915)) (.fork (leaf 3580067) (.fork (leaf 3678243) (leaf 3678371))))) (.fork (.fork (.fork (leaf 3743907) (leaf 3940515)) (.fork (leaf 4137123) (.fork (leaf 4169891) (leaf 17516838958)))) (.fork (.fork (leaf 18322145326) (leaf 18859016238)) (.fork (leaf 19932758062) (.fork (leaf 20201193518) (leaf 20738064430)))))) (.fork (.fork (.fork (.fork (leaf 21543370798) (leaf 22080241710)) (.fork (leaf 22348677166) (.fork (leaf 23019765806) (leaf 24764596270)))) (.fork (.fork (leaf 25569902638) (leaf 26912079918)) (.fork (leaf 29327999022) (.fork (leaf 30133305390) (leaf 30670176302))))) (.fork (.fork (.fork (leaf 32280789038) (leaf 33891401774)) (.fork (leaf 18322194484) (.fork (leaf 19932807220) (leaf 20872331316)))) (.fork (.fork (leaf 21543419956) (.fork (leaf 22080290868) (leaf 22348726324))) (.fork (leaf 24764645428) (.fork (leaf 25569951796) (leaf 25704169524))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26912129076) (leaf 28925394996)) (.fork (leaf 30133354548) (.fork (leaf 30670225460) (leaf 31072878644)))) (.fork (.fork (leaf 32280838196) (leaf 33891450932)) (.fork (leaf 18322210870) (.fork (leaf 19932823606) (leaf 21543436342))))) (.fork (.fork (.fork (leaf 22080307254) (leaf 22348742710)) (.fork (leaf 24764661814) (.fork (leaf 25704185910) (leaf 26912145462)))) (.fork (.fork (leaf 28925411382) (leaf 30133370934)) (.fork (leaf 30670241846) (.fork (leaf 32280854582) (leaf 33891467318)))))) (.fork (.fork (.fork (.fork (leaf 17516986432) (leaf 18322292800)) (.fork (leaf 18859163712) (.fork (leaf 19932905536) (leaf 21543518272)))) (.fork (.fork (leaf 22080389184) (leaf 22348824640)) (.fork (leaf 22483042368) (.fork (leaf 23019913280) (leaf 24764743744))))) (.fork (.fork (.fork (leaf 26912227392) (leaf 30133452864)) (.fork (leaf 30670323776) (.fork (leaf 31072976960) (leaf 32280936512)))) (.fork (.fork (leaf 33891549248) (.fork (leaf 2236483) (leaf 2236611))) (.fork (leaf 2302019) (.fork (leaf 2433091) (leaf 2433219)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2531395) (leaf 2629699)) (.fork (leaf 2629827) (.fork (leaf 2695235) (leaf 2695363)))) (.fork (.fork (leaf 2728003) (leaf 2744387)) (.fork (leaf 3022915) (.fork (leaf 3023043) (leaf 3285059))))) (.fork (.fork (.fork (leaf 3285187) (leaf 3530947)) (.fork (leaf 3580099) (.fork (leaf 3678275) (leaf 3678403)))) (.fork (.fork (leaf 3743939) (leaf 3940419)) (.fork (leaf 3940547) (.fork (leaf 4137155) (leaf 4169923)))))) (.fork (.fork (.fork (.fork (leaf 18322358344) (leaf 18859229256)) (.fork (leaf 19932971080) (.fork (leaf 20738277448) (leaf 20872495176)))) (.fork (.fork (leaf 21543583816) (leaf 22080454728)) (.fork (leaf 24764809288) (.fork (leaf 26912292936) (leaf 28925558856))))) (.fork (.fork (.fork (leaf 29328212040) (leaf 30133518408)) (.fork (leaf 31475695688) (.fork (leaf 32281002056) (leaf 33891614792)))) (.fork (.fork (leaf 18322407502) (.fork (leaf 19933020238) (leaf 20201455694))) (.fork (leaf 21543632974) (.fork (leaf 22080503886) (leaf 22348939342))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24764858446) (leaf 25570164814)) (.fork (leaf 26912342094) (.fork (leaf 28925608014) (leaf 29328261198)))) (.fork (.fork (leaf 30133567566) (leaf 30670438478)) (.fork (leaf 32281051214) (.fork (leaf 33891663950) (leaf 18322456660))))) (.fork (.fork (.fork (leaf 19933069396) (leaf 21543682132)) (.fork (leaf 22080553044) (.fork (leaf 22348988500) (leaf 24764907604)))) (.fork (.fork (leaf 25570213972) (leaf 26912391252)) (.fork (leaf 30133616724) (.fork (leaf 32281100372) (leaf 19933085782)))))) (.fork (.fork (.fork (.fork (leaf 21543698518) (leaf 22080569430)) (.fork (leaf 26912407638) (.fork (leaf 30133633110) (leaf 17517478012)))) (.fork (.fork (leaf 18322784380) (leaf 18859655292)) (.fork (leaf 19933397116) (.fork (leaf 20201832572) (leaf 20738703484))))) (.fork (.fork (.fork (leaf 21544009852) (leaf 22349316220)) (.fork (leaf 22483533948) (.fork (leaf 24765235324) (leaf 26912718972)))) (.fork (.fork (leaf 28925984892) (.fork (leaf 29328638076) (leaf 30133944444))) (.fork (leaf 30670815356) (.fork (leaf 32281428092) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨bLLLRLL h sub fit,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨bLLLRRL h sub fit,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨bLLRLRL h sub fit,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨bLLRRLL h sub fit,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨bLLRRRL h sub fit,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨bLRLRLL h sub fit,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨bLRLRRL h sub fit,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨bLRRLRL h sub fit,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨bLRRRLL h sub fit,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨bLRRRRL h sub fit,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨bRLLRLL h sub fit,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨bRLLRRL h sub fit,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨bRLRLRL h sub fit,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨bRLRRLL h sub fit,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨bRLRRRL h sub fit,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨bRRLLRL h sub fit,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨bRRLRLL h sub fit,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨bRRLRRL h sub fit,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨bRRRLRL h sub fit,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨bRRRRLL h sub fit,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨bRRRRRL h sub fit,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,3644650234838872628229737811970,31583474091724636917771,186104251986542214890497126556064026640,36348583872420101510567642270797844,337644439144631823594504201035474407449,26611551472501694385986224773140507,43974660955555465882030788471492637,4476666847251496850742612987934,204715715923834479875035254791665913889,180786690887054981592196098807461842978,30402882629360525217827,1927429783600185647612524529085814716567589,2795589178279578608743152335584827031729545696354209435689,43567507215594198805125342282715179,42512821916204311943080085215842348,206045106109574001498458168018311352365,32886730854116157514563312765433374896712696565809,25151990491887668129870123727786035,40161567950068951842328705229721654,334986226631124635566015799560618381367,149555107611017002656281555317992886338,204715716399240931661029344854877540420,43567269502090665129625028923592774,186104251986542214742670987781759832135,1355834503622278357958254397286919171379282,394962878879110279462123738504230629966330279819988041404602912860,4753999269073820604872522731613,180786691055414826934773596026428461150,3604797711882367359096363074104510154602803547255236792419,22717804196366732980586532435136613,3169205089899514502266808701030,139864739943,334986226631124635566015735788138664040,145237708905,110339657835,337644439194149424428049649083057311854,3644650234838908665822849798255,337644682622678749505226878858565652593,24989711405599679413259709092335731,147387617396,42269670743487100654289191162679414,2951377208353343733151826251895,149531234424,129667010681,146314006650,139865002107,129667797117,146311647358,204710523527910518759121982963243946111,334985983202574757716887362800646361216,139864215681,142013272194,3644632100508856551023087980677,142011240582,15578396065443909484708332898619528,101030090274871637800221066389944144009,3288099320137791868688260272266,24177731657999892822884622046400651,3288099321908733349556975440012,310730685032267724477960333,3268289863133344097525284802702,232140323415797669238149264,47375869029320258097297,89890915026004744079680956283949444639766168768672,212692057929625910616795628322530791586,6154882267793533346930356730734165266135311712500276596901,3169281252668872079474821173419,26611640623527778859129845882032307,20202993461656632660168403024515260,196739374274607258476056057037340283069,25962752021863400093065534578921665,25962752094399687139706233443356866,24015492156778941549673108508283076,36348613611995264012430942070116551,24015492156778941693797094019338497,3383883082562632111711537938921464075488991698340651246658620610613511,204715715834702797636837746145349112078,112546911607397776044286712184767738778019303297334,1022715907266599121046989455413602024449176654532428858654132498753184250213152681080541188429,27720770212345047568919623844266923895944114179794003997658508278032011608,27941653094890763764731829652247387883983682399248672901290972593469559133,97708643541792084438637597717119275361,209004190203027195483829063202642501465242642108880671530757198184,30831758462400725410223732161384837,265862476172014914599720371987679809970,15239654589689536324323407521287199456873397078234239685655862299441831739513265983970,2795051441373204708997610451772944348012381144920969931273511580146254307741196922966623346321919287045350586451440185996787197415935]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 14493349450650209556806951677270075552283086778752962560897982264008964872910677765219536100273532101178980525026939470821885820900998300268020686507664605299218723522296707721229028074167823671795328120590072404948091937120633811550530063136651831045852872028513365611553372276014259228183631625925495788066953577290695290138958932998883282632841973467209187422870466075211198543628839127713164078275032159586446403245885405938325417690018710517403810391616474011410625128223820749526890606065778786995517722882334654418554314088593112228972753327246645507983876992529554093333825096415606044147619938573530011737456362365949815892363863116491952641040069568893735757730488394692665317331314819378054877853326644286574331415336061027178266408075356643017218358940116793053305160781696409862753128141528479772462603075255731325922506453657955350954268627458563182099770301594399827798357409256296583333792807014404852758153652939653491643263895755502379761869382026025658272651093148663396560459995284463904510827839520543122582929917801923427485420824543172533943309539491041528239795587948439284215112179827708519316334113627042474557892103783134582357758051733876351471188586013479387571248799662139255583798575655200634738396459226334299632916197233885377754520149152572279965258158512777727257967894837865585934048574537425162788804549753592298063722088130121756605995293427026215343583521162349165065299001930895126376407225330426813449966465609025364946396627144571332419704574650346450103763357252062940363622817778031813497017763636941732561578439366240897013916601178069930227670820841251579124704753237209370141628117739771308868153235002825586572659736578832652942950892097002721060307327825609594555706310052373381881344383667392658976422649587333439810619739871380589276269342561988727665925338867124479401658652084992717879897804534386241501700561591702076559901218872620663176489668316494657641668166859607570939667396631725621130783049635580830470781331990512444093044208821694696425952385525048751657095783148822143864695527378746290254363157356018336023852301280139097945421213581718827466366213398930238930652597615841617154932829925334100698474100833902520624217908256346875771066044598155598514492010738604658646945912165318439171023595072223197432710668525763963415767987978395140484147500904830201652961154673746271211828005803075890996193925744673035558311670557752897224791598976006785069855908895922907981034475977526704950904620777548375668970315157598653633101330192230339602963189421900765153222497384898464489230629699176651471321266272958526467280246462965643530045186107696341842627990543308677038426391948861015997922726369259049012202994116395119150001383809117650860096865649699212769360696723875266059188492290232956978373181783186605519362716850405439898014993045156424206563142433918015452087152112431984682985418303656576204710495865308975739302851271721996201893562595887765575083719457263787744445056200663550018879774271006204154724336890260522134783057549454044034011338773699753990649387489562069720952209721001612465426205423751947761925602714398038687312144737947347056682959745832407356239121638)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [15421794641439879961400319145118869700314054650830634090522888912672127379568960213517,26936109646286007343011323707789838,1807715528376092308027882575648795357778448,315254232085284384002251887167978319286699336923381674696502433992838534022966039662721279856478705065042492535181977,43162096766047774152942870219264667,24989711368122979023220606944547486,1043087263133655644517771873230188631116043661631431765511718117145955194253290114944080417456,69453588600572955364562161465817273094985939056826014923147811485653675952325742262498717015207940966,168167545173303350404452618177898386297,751328401830199965595201289394025873053751355124290426,220668398865760987745790957904384791439,568963797815893664272333092495650769367964825742321438887737749101527112953154205384845349723235101545430,568963797815893668252618915398183124832235437670608809813685026635552571720251446704726412482372289270776,43242750948432238402841872903017466,6091989279301404698487009460410974609294477901853823120092572478775989009748681059390802662535035625568048127]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 24857928944261457816834145906759854497404658979770576794963044622860935472161210564120165245245045811205031587306987469034249097672687717759764025554875784582224693931457646324853400116082795696855654706431603696330829128801255163680985739134446574355362365089359907911934751641019325809641711386326700593958756598985901210265965602264147935248471235191438959480443050460737993752373261990910234132792181010481214176192585564459278880716727764446256414647482333030245118657814194114394764401030765136998025228655602173323985865808645678628151115747982999723535767983896152958732940424423632623557990122682339451808751276606522885472859390523508272883816978308123598724154185325671836936226058583634279471605027904297698540987873459285265525782377292242588781485984265463674815821058269347949926462657573202771906485211172143109775490496783083789332763471966251540192536696666921967289192144730388887923930080044205384781725499238025485363351980889221824372397305873232631763895030296628795487922756299981641199871156646116842306259728247480112467618269782165650234869693815502219638124826710831651083440483131727269329441151827041677664333064550968033757186760223088664071583613009419626518953567714894248605019271428040095917147814823022868321580003309278095666653057420105972379397370520225815207170352898685291348670218614213919137012680427681804291426045721257928172768792813735214447416861194329191991906908726043000371877772634881263860512910802510621548873986343459301906494576640476357454693307264422156942122677063936818843029281387319248049771167209767601328973170021931881381032670248318642329177038907012700811755566607122843785528561233208065594775503136859559166247219822765945835060932322168757738705057607002637928140429525198034179107689377054658121696637781919950853743514283417511100150535792356491536439121742454429852407728597838062281373741582800890292343892717844472709824721346211784883509167911946159594495859173908731176694893866497861508277074548192955786418156690849610434322707052419595990647701803787451876888674351778114662480445899571974877906935851424599146383183215486927950687283623083606769315262229974635043634574844359873999471045311603549726060359284070382231929228375847354582854065008474266923328625095087052434615915390054692360826251757582027286008754762914286101050629927922476726466601342440446253121496601124878649517623311421940100317121141992106265582828314441712138354156479510977853108975399054459766629001393869626393050057317804634072811357324538236504747575284931650591879281693115023590722266828956137555962600933337647101776037297420579364501118180679368873499669679235668893769325506990817418017693433684308783837701695150362879908752659243693319218952101409048383379278248507665817552)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [180786690857339584946068513693184037993,29856964834787578064664690595206307,204715715329584574506237204186199102650,265862476172014914599720371986606068923,4753999269073712500876392764604,2911758290802637286683556648131,2341300877963929563555027474510490168104132,10544766670267242479508822560052658959946198951089966421190,4575694797429831507103958144201,265862476172013705378752852179152278730,22717804197572706780649241734026443,29856974723800044570451421764785357,20991059131033787777540730499958405197763388491958181499986805979132938892071614933257283447651435797010449344166426621088975,2562385147830960970405542898814710223302630551898898951938310070417054851884989963600427199724084479310922843448775120081,180786691213871151963536491380830639314,34887794776707811614253449079100628,41657524977320113908159717963498964063937754141912,122047429718497046194311240301905140033911867413725,32453915510862602248077773164221663,42594189297145527381072347183256801,212692057483966287548203083734434747622,4575714140242945341170752361703,10220398796649574549398608979918552463345987422533028248057179481818690465654315205196609736317058726968268011,206045106198739534249954757431967028464,712435287729577842230878858640614060356030223094125813,23447356888771741744569669006988536,478950532729006328413018994343735838682428207727449339,41945152189828673927506035142104316,334986226591504507170974256626002564349,1408687486448463336240141428848258506107578859325614995989843177173851058057129902911750011182622377809074509551001936895476714542334,204715715923870748239973569215937516801,16714210981492461002214066117612803,999813279286761791826310117152228161210990778504025350,10073614885226209972655516442619218899135007263226258256137973796097927401584652177480128548918010683028772104,7761768280308217888951808980154715262812069754144630883410484245995909142487459490945549847383003990981711115,22392612138036380899976930207601934,26936109663212001835288658740385041,380176407275923842260080016913644009504578146004178196,10000222929514527684295906720934142094298089792654465176097568994762409830467724576644783314416812230348739862,32453915510862602248077773164025112,25962752096817538833002882751960347,42837340469862738669863241236419873,5268800961895575607762986800419,5189572799381311270169442850084,43486615319706200879726026239841576,10055266896298289400574566422421392180877207352394503923067271126907695979493848212038463759691455246826050861,10128658852009971688946112691071058962982697432047888919026873969768077511528679725896704353390979268795798830,45434994447018386152554990564087089,138791327026,138792375603,138791195956,138790016310,138790802743,138791982392,138792113465,138793686330,41944676733798531495709248820712763,41944914447302065171209562179835196,139867362621,139863954751,139865527616,139865789761,139867100483,42269195287456958222492404841289028,5159862238438462143571863868741,145238496582,145237448007,145238234442,145238889803,145239283020,145239807309,145240069454,9926830973802845395912423905319885334924027103919488264218768110377164337514989149763647361518962639089276239,9926830973802845395924360452284475312192599713001080180137966151902028298432893062786542720717288208378991952,146312959314,10000222929514527684283970173969552117029517183572873260178370953237545869549820663621887955218486661059024211,44218049870799285927118155486926164,140937827670,140938351959,140939400536,140939924825,42593713841115384949275560861865306,142011307356,142012093789,142013142366,142014453087,42918232394773811676058716882441568,42918707850803954107855503203833185,143085311330,143086884195,143085049188,143084983654,143085180263,143085573480,143086753129,143086949738,143087015275,143087408492,143087539565,43242988661935772078342186262140270,144159053167,144159970672,144158791025,144159577459,144160363893,5318318563466990818758951769462,147385390455,147386439032,147386045817,147385914746,147386373499,148457952636,148459787645,148459656574,10147006840937892261027062711268885681240497342879643252097576638958308933619483691338369142617534704998520191,44867086978116139380684467528078720,149534315905,10220398796649574549410545526883142440614560031614620163976377523343554426572219118219505095515384296257983875,150607009156,150606615941,150605436294,10293790752361256837770155248568219245451477502186413244016782324679071997689146719054850330016582748938016136,41864200768830801872999792976762249,42269848960903835281478738002482570,42594367514562262008261894023058827,42918886068220688735045050043635084,43243404621879115461828206064211341,43567923175537542188611362084787598,115653545419053406296586808469196281231,127616597381139409817474135336864093584,167493437809288859307717168816780907921,41945350216704183943947613135672722,42837994143311386508185462827783571,42270086674409139736314939791775124,8762595218031459531729805416699285,42269611266746657269405941041075606,43567685481380364176538565123380631,115651598228505712549790953035593553304,167492788613715547790515867301322298777,136919246339342239578329906315002254746,43163225779453746131677400647472539,42270799756893072633023721590887836,45191149885203199064922868645238173,45515668438861625791706024665814430,43893095480028267547037878207059359,44785739406633699313910045381367200,43893333193531506056603218662593953,44217990394058842542234905365321122,44136959851301934857934275641284003,25963197756440607443559670334100900,3288099321908733349558587889061,70047594940078510556951096422929863748587892360720487792957748432545359004899653347086669182400601957279675291046,36672854840490146402280107889759655,2931578632419250345192301827496,220665883797424726302504623100560577961,2931520601028285667213412930986,3169281252668908119266956416427,3169281252668872081673844430252,4437086614293784211702045218221,4437086614293820249297304688046,3763492480381300689683561190831,3644650234838872628229737813424,4417277155518394959670354580913,2674044787859293618926168249778,4753961791930654664802058638771,4753999269073784576075503769012,4516285764802221305012859180469,4516285765982939033117443495350,4516285765982939033116906624439,3307908780684068547398021354936,3307889435804919377075756275129,3307908778618033211142551573946,3307908780684086572792720856507,216680227991626147811965585191812044220,2733473164185317259833700914621,4991683760158784831759117456830,4991683760158820860556136420799,4357781079346364821934611109312,2931567749578026538715247285697,2931509719957967308410813945282,3248480404358026903089242707395,3248480404358026903088705836484,216680227991626146631373964474400740805,3684254645279851767947855533510,41216362200272439403626001102968263,5031297842006212819711761978824,3882383085170482968103345067465,4991675297235325671585865274826,4991683760158820886948710454731,4991683760158820886944415487436,4991683760158820886948711503309,4516285765982812925730270483918,4516285765982939033117445461455,4516266421989107470946063881680,215350837716757361801984392577199216081,3288099321908733349558586054098,3288099321908679299764377228755,3684259481425906158219733636564,4753999269073820613670764811733,4753999269073820613670763238870,4753999269073820613668615755223,4971874301383395579727426819544,3446574990340905884941785372121,4892646137836059539611008308698,3882421773158037992859834127835,4714380351523042100809141458396,4734189810298395324043813131741,3406956073380423191238185063902,3406956073380423191238183491039,4437086614293820240499064182240,4437086614293820249295157204449,3169281252668908119269104424418,3644650234838908665829293299171,3644650234838908665829292250596,3307908780684086572791647114725,3307908780684086572792722691558,2674006099871630507778622297575,2931567749577900431328611145192,2931567749578026538715785074153,2931567749578026538715784156650,2931567748397308810611199841771,3248480404358026903089244673516,3248461060364195340917863093741,3248480403177309174984658392558,3248480404357900795702069695983,4496476307207549781085215987184,4476666848432160529054062220785,280485769175771769356346497237945357810,41216362206317068411627154429089267,3644649025913053013600563107316,36348613611995264012428742509991413,24015492156778941549673108507727350,26936159182022499016046890506032631,36348613544294680262278551577204216,29856974740725743986881171750917625,25962722369331634563314672255538682,41216391921713714539212265485669883,24015492193046716318264766279849468,26936278024266122892668084519572989,40891843652658051479112226904380926,40891873368057206489992163032307199]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 10658205542320095434576662293194515807595208451941253860853820340916050051118287196795230036623526758947181734429188302956165882888090178954988227327393379477800926625236701800650502474623606688527401334783146906254890420470233398936374235158385724218613688226258414464589539850809334982597003522047383390984549121363127769007932798872239967526278939318780312547975731789956051800681819111439859181878220635394642074374745407562689054842447009472093724483024588098241414040199750887297234379262410312084586738476467569916318542112957544454479590698720836676499600906871062028148858068931690253666825210622594049640963971265416286859496057885510652271782935534908587535795739185690240801950982612378070840492523386450416571219490587220569456002911311374257142440354163955364920536879120625652404638375192358228244789466706495534598403260692988658257779190669077396950461825830686794033798131725501857720905836516977914857503543271151498318318094059068690527714791261911698636042810601492953743232713676538033722583551190730162858940558063684727044449466524858011366243554268735662068835210954588868446818334492818518871792682749954432430120043985211385562601224893190144370558428641850469651006146947383330156271877924545165709358690111848277075811130931119078474480763133102740263823516256100612188052789247477625822159301639729573391920966809546717958282473984463434033600797628802593620921131966535541611426977912852732343423439282834157498773762001193383159289415030866953325814072897419037150590892721633857527953354170462583288426585627254967827078908296737005147827859734915124555987476128819124805716749707957542121357736319672318284547882899328956028197476454916704210653066299091549772207788001938256161348452680584191623630323411266711712691611788243873463873878455557624218446407403034171836378148075140821275015298925489803794026166930388536129030890530898684441759896741967486025676663090837648076065910669008465140976759044454289621283219253578677212267748811273323760843362211008932181405824584484489713073439728909523189127239689063923706843246346957086542833059990095610071414474266915827292413440488804594976880879135655728371508210092522431497636185080052025632742207620103266035469180423654659564562488444545475835472307353689876698850938350777478715977971819655186890959357044188588027405977623261967165612174759808783888092839407941130290957411571049896750799759617186224547289735504568790696162826599546113469429752912032996536905062764580105934548830783062031891660892308873809904023708638814273422571159005126074112089713194852918513151981745101025470114658951581866105542984791626701670214882774354298345515543735346544469992933534059801218045855339102325353654173964983078944890524685276138314898198676612116033786576937065333022670326968078538824378587881628896225807747676821081649573706027583272860125518745028839437191239576327812147661222388888473253730748333438509258514306538066281179052869612753504697981076792304282632141220248852456726948352546316527718792949058124691805976952292240115887641636848524003209262895671272194627259073717967282736727988402117036018578470441569438110664038899514919024309742189327963140632414066155178631812257507186537424212746698006113896004218008828909843588039286700973416844273059680841203537587518522516565397290702559626329318489593555449496354421552300938629898783109827168306374055963697788848165507907264827792863675195484831937161095348641121102523770644604099902136119723881611550005575089839720352118118197137079325088239022422171121598742863039074290078619800848538278558994771060039201009878727863561679533727247870549956641201039614408034808910835691290289429003026023582994554092409609924945913076862074643242878881324622172563732915234062325891437634694923527205648664672896491079002041904114390947957485170421377485330618399895828776760840549574086745822867604481254283173583633226444419710604963823781229992754005685986489344229864407312351253516775603369411233)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [40891873368057206489992155247580672,25962752096817538851015082238055937,40891873363220765035519318435796482,58465641185927091345972810622146091599188801689091,4549711394572603867728902718383357571207632389,34888101768912445249870628528559622,35374939035030261663501614721930765,220665883797433188783241912310643987982,2341300877963929563555027906856054395672079,354244615838900883189965544579389298193,2896650335649181557428597256690425469670938,29856964820279730287409215859889691,38944454997077481061004461380474396,38944771949623418457329287430149661,4516285765982812789357272012323,265862394982955378107340423002442962468,265862476172014914599450145013847561765,24015403025096113002293316307949095,34238985495089327314007140776121896,1481023850745019859579198114395175669470762,220665883797433188783241912306348758571,29856974740725743986881163159967281,41785318183252461869008143534478455603324388439471636374623800,82372746414475586769506851614831562040105045327180416023089436573632888858631203303368267513645260632450003998266,25513157721147634890832986995585722050992880147189117816739392,91714892801540740355956259979051239932860737852996,285800814810790392743513773946933843527,2814898823222011153470953464510555282019912,30830530399283615249872336041449034,265863855375867962913309200399693518411,3479275619725248328983523385117586881175983693,38944762012251852933385782236812878,212690516020836410021178806148493481552,212690516020761455292052988652118087249,2874757946501646635585979363391870945531474,2874788520043643710325391624171279861749331,10055266896845168929146400058664793229465411211623557091658083970433720940703405723053292890633771389078836820,25962752094399687247816819930994261,82523053139773112096022519646061095890054699706011067515662024780500507344054397707167477888608957565390710478423,868893098436704487309668820865621686774271911361405482066250110553,34887626399937359663845067264857690,20991059131031983968390029679566834328301421264358264244157397260758590997071330327775975447036529807790411539606417233253980,84326733843343416015041640744395306727079223903572657176365224246637243875342416991747598719368459929319236539998,285799435537612702230394078295844394591,38944762046103104012139907586725472,37484091789007808107531414598555233,25962752094399687139712835882325603,10986125390056506204159271931894597135610530415740040255078,3288235946907562949865550255719,29856974723800044570451414247577193,101033011466776199589308067765889013355,40891873363221060489695665292318316,30830530399283615249887734573471341,168167544658358983969642579409851127409,25962752021863695313050305719441010,372204367015233805325378681560091399796,38944762046106646003185838929745525,789933791124084308307257136181334405590495886838639223419206932089,40891873368057206742228927343400572,212686865177187307444816908431369082494,26611551471292768566375994720818815,26611383109028836191610010159289985,66696020751470984733766391730077383561898155393595328294098566,61873882743110768079272927116355900239228074247995471080003212,6277847115846370821467140974825888696683067803344462157457,29856974723800044084053858399327891,371667483063232988365621621393456171952621159625751377322721973197793829512646363987003669724311674876754229508668333264908424852,40891873368057206742228918752417429,40891873368057206489985562741315222,5085147091958021717304656613995520022494385978,5665069926916418109239340080740348069509666621,4660951431707867745106970078016327311438103210214414781912584407230283093478155495396920331897284454663690135,4728248030571272513877362856824835262816524185,50622275803489255109738322176018331749654598552502809919821749,1845466295299234845342836687284583062357627685189228763477740019468933002141669319,27941626106970520194129159494628430493493015514910139883414589685759514603,26286993318060046824709804441835500,2049166596799992550660692073572612229020670918834532535037770448017397,22342537726892950545763639818815854177619362173908589912060490394948138465133188388863]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 18727658832491914766816085696446919304085530880874970869250907433887625191225583348035042906264234046023118471320208397923541013054996487276727684326066596278539106950324868848633403037343733360183265339144643768689115645655023827310340033375361165642104693836230761231436233417348875676906877302003848533155600500014119501932110793441944651467434105396013873494798674544522498826952355507408163925119277459467652565858335985416540915376607715368664729740328485216062979280109671765597735101880256678012244792286835631328807706166359254127949863592521343978537831688602895145143452872822689640483231590319795416222340349213321082843797461532019831729970594177832408688366960849274039915648717618978273996783509619116946591257118209554391881564549747917590956796913310215384172610714737648656957361637674790392486842751596338605885372935457213283487135393521299898379634683091081033438162138543494543843709168966523398155740892308169208894531421928326924636164254857270984697971142041651430402244462810455588240264209624745020782429664884580247242983502204833988852109270956686775939396183843330453629775302186294893890520615231536921159238020430528537708659077083011181436955343479797605604354153452493800300289478402936698399964083169320500470008276586608196336441142019401351637779060499486423734031088367395968218613284386077238076757927088081626428801476751340751130036697307961262101259821569457131924064670524336647660167967276425992483997432406341507006555712430063192056933203165673909461240792474404526035026884992523664880353936316283147958195113583689264064819941026252436480826730872740903814257722994827110307444199301179947151090833799008296011040374674731793688652192302150532158338919193164437751912940226481368511293770135462147732798354186832680512574624513388748122284650112533174938796070685329005957214929961251555316742122789040850456606271575035129080015352180191777176771168717750979879216070248231525812331193677260209367504147255330022857623318164847587071332465366365403877130724709198173264433087022264532508855067415558094793352124925715558891467628146676493291399176304095477120456010736685564099042010273517961993644155428614572788195188840786559756109423269862813280428393115897504991034051800266477513548348091505422381101627652303303906929906410894273417947912255772219429165636352017426617230458177582456530558454828386050689162720069703419959405897567573004794928752295645347935607183347084336891094224942714965735306849700268201873877347390713310225320598263278637605012612780898114233729967320288374318038448756651431741161309086068416913857406025211955592517459856198861782953403045440639778984982707135600797242396220442073280395182855724761553635811448149608321874649800819856839837882887904079375485378796514087943418540795088398085363694016659251196138816890101825829117779372591065049668190733186062851438672932157932124435915795876066601739246557029694021789507745964131000738537475596584776537052119260657467542002555632773664666220520640775489105052247211345024548911262781693039743131972455920371461272121805447660367985331542244868514)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [204715715834672574343773432228915320837,41216362206317068501699146976499779,32453915510862602248068972507732058,24015403003335005581424214561462430,993845963730392202492330809936374427959917805433887112,204715715923870747649659740058528389529,568963797815954788285184436772081079603754857486856113124016609807933945490398599434312066379496074353052,174443973988401363246565036099699655027577094983116954663274224029,568963797815954788285184436769365766881610319319513892663051094758380378605668581548688915349226983102974,36997412994932384241343690982038015]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 47992637479537335671579754154255763333929752183567448329184512488469644967636882945536774454866608933662537976097184109770312152299567909138340267153936534148173581265137654374587897825587319069107554778442080534434784727221302440179387611835216048738400755729309929177542505374958124730441561869579875618335323746963413249811037560286620877560954113469924577346328844367343708716645577520674844149844874136581679905790810364428042625743019029285198947936443748675760030595335786973437919006255629917212015299818805169772941195379516694002293100222666442298204786627205488252912965009162956491643858806111642097853799700498368834040153619618171673555877994538232494383499096544169000714820470376128211567407344456266443136639546074301138973316860171646053881922427536949885143981393506078214090595794452378132338629106435087292916825178512004777148777280845482711450675389468906977778554459015814947525819962088874636637989127235405270478940467010185295880977530308067273487678494550244852202870634006558286862377236701997062664879221623409277940679809976634604670123238903153067130965648483409299572194259072601198367321222368858850199963116751366361282848970749159850688032249599324783364947171483319687831839219726581911642883216485280284539872102351058583751840987964962421395210558760891785675019990950285895587078439207511917243694275486032459317797346480534470803246412156764960709995260029606854235968672333765026142926291028480892468950503359149426250539792215163609329286630409849946351228297906104828999474829412883147841195571533956646096687562528391877405227526347238560733314416977852579037778272958533223958274738187072448249313372308374360553372162982603093705875513728058159684632195434682465764008963885735688426189547629836370310110231952193580595881419776375050955698418131839688334592498548670050356272977206484582644133470927453412548422040872239443058171757389422250598328548910455847550837715806895899033694051970118200101974275907119691485681296970786103471410418404944861826727502691103561625235242113882507247589736080746741785860468171905677053433484661470209173948703400891912035722797595701915417174983452616852428133614979804658998183228618040385608274126061134881225063533205069437435649459638617043189987017617819370234591022262764054244484182774749185271202914898668235519867875850656123270080139329072950473770900262439675794738671951486910411232464477882453301949225559536592568133975931602685278458239045531804811500330059432372153746038254726162821824266558859661500346365759643965508419326451625941304925479870523573675358644967919356236647451219743218401917440669376492779996046361649065477152128669820172634893615838765875698549705856730830053964511419833704777780653417474645264014469648446255040184168889318037325910258699004717642779559917748336723469)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4516285765982921018718397143552,40891873368057206489992157663500801,3288099320875715681430851164677,43486476661956663344217073532377606,41216391921715633288841700593539594,372204042546194121397460360335843203596,34239153854934227403866758027778577,372203474559489802933572223882201471507,265862475855098635551324661907001448980,4991680133381362016668612303382,265862476172013705378482625205320030743,751327671079381300143742187551609514912241527158020632,1481023850745019875295676635358312045746713,180786690887019922300633359198328101403,29856974740725743986881163159968286,40891873368057206490011954241608226,312791155741084102832607749002635401620248119045380176413118516583185498273922090326787635162959241710806442268793380,353595011675925481313622101479824366117,4991683760158820886940388956711,285800814810789183522546254138406312488,2931567749430452586125570873898,3644784427818549221708359277103,36348613616830967308897256181635633,36348613616830967416983647238527539,676028851321021334290816729725150082851552633276596068826770988944296414133880773101816984436536033277189967180831284,45191318289781158529746954191280694,171958756401428789473613662015367300052038921186067445320506344020078481122963802221475881680401704179519783274559516532617091640,41216391921713714629284258033080889,41216391921714895220887385137388091,40891873363221060201438896029604413,2931567750906282192812317612606,3248480404210543035688134416959,36348613611995263976402144514284097,40891873363221060363568482614942274,40891873363216485354801648857946691,3308045404797508481961135905349,40891873363220765053538114991790663,41964343434077515671559410883274785456876090745899158254309677809013168713,40891873363220617479517355325954635,253903155380974455616898176337311636044,30830520495764334128664042811562573,1034939119228332536935333526844033721616517618565106754295421474346240195117401398126028364366,26611393006504373730557868005104207,204715715527663444600999124053932513872,26449272401930183902095358774319697,3248480404358008888690196355667,397739251164516792961964630,446096283949101959950211673,1030085803425866628615685380700,11683460271360928952060639893887583,9927160217100231402313021733798927602622546689661304805315273754473388647149425404782805299784029655728757344,138253991962742876746046859520825104994,171958756401407854752253603243269329387142554988952452635636950577164528709528288414840665495737252967783032257238538194987883107,34888101768912445249870633092192868,354245183993966258135752028319805184614,58464347726359393263394925259490179919842860407399,2814898825899734948486219871193763530480232,236968727547448260767086522290024252662352056466834517009813838445,289791500574969112473386972039515609710,2814900155290158316873581431276759979203184,343615741612568149783125404800753408625,82372746414475586769506850619699421997475328748686054252741876646059985554172733542127360624891540536081950808691,79197346420,269408099157023010857464874322448136472502234062625401,337644682622696886934710375181049502330,25962128096455789640779783964760700,285803329829580036330057194135986018942,24015403000916416018380015402785408,121319087369427989526499044688662689905019254315650,186104251986539796595883853344057596548,36348583901434321181318742463748742,3644650234838908665820970752648,993845963730354090201080174089524756296421469681982089,42090544034738799311524583846551139308658440454138824859440122152104035483362513130355113319940372366436845329036,24015403000916416018380011912567437,3169205089899388377286107470481,22068687852419423748623281525496468,27098557110553816461373319265327766,25962752021863695313034909334674071,42090544034738799311524583846551139308658440454138824859440122152469410892695238859906034528119479150147847428760,24016086405474498940258565040118426,8478221264718500142574252251906324247482512331288277757519221793846744875381559695879368358337179,24015403015424706445376282910923420,42090544034738799311524583846551139308658440454138824859440122152469410941695899696521167221478418755431195318941,24014927634359181999515119844039327,25962752021862366931282223063636642,212690516020836410021160769758677703331,5138005863615576087832590801580949622638969781999368268974624286190113640343737755922994045554594094147279527,265862475865004573717246933364547754664,24014917718748576448615305640975017,3644650234838872628229469379243,196739779833647096794409754901029821101,353584951580955029456525739244800514735,24014927625896258540359344638302897,29856974723800339790473561267018418,353584951561122601090581810463697345204,350936555684355638941192705867319155384,24989711416483701102559725712349882,40891873368057206742228926537702075,3169280052597579692217973643966,26936109663210230929838783651519167,29856974740725743986942745207380672,36348613611995264102518327780743873,24015403004542750683297541253536451,2824648595313297358520396930014797276909813302888900634611986273673486901908805491739071868970003965304651440312000027336,252563623901301424001009853841909652170,24014927634358739277657348667316939,24014927634359919941346655232826060,354245183993957794326849152608494525134,180789044280397931634582743388680100560,289791906767859638938543304787067804370,24014897915335315691232747059419860,40891873368057206742160748763060950,206045106109574001941288112178397485783,25962752079892577412450068075027160,29856826167368552865974546345761499,36997412994933269685059215350307550,2341309521597240974910751986740209737210592,348267877318712142683245419468543040226,29856826167368552865981135898319587,25962742176372263003291684005386980,289791500574969112473224703885473127142,20991079307324638012649736238245047707952531477924000530799433135952594245322435000201189132256161337539964138725434548394727,344805736732580243960009390870946933216529944200305253248533480670036259437985496139163381162662569768470571707898602,359053624936848659371367150,41468604950067456088819,2703702151933648721566110948084,24015403004542750683273349849848565,26611551472500956462171267321207542,119487049062536744747188336620579449343968407771552836237061012053584144002176322443821523751936301817,14385572634149107153797480241752643897656890574378312675282603100018310888193123974993494807780093,117846611018949485803908958140437658827706802052118065768541959329788571835007480189713945748901567234,162184233775764140360870569237741705988,25962752021862366931282220647488262,24014917728420573355390289171454729,337644682622688420911333418336500751115,38944762046103104012124503417592588,2931567749135250637747737107213,204715715834672573900997489475398572814,8789255660271769926165393288214640189557503478373612742764122087566114551893004597983813518374665867847899919,22068687851210498055109441380162321,206045106109543777467506034965490146066,265862475865002155865823887885035117331,36997412994932974555168432090946324,38944762012252443247195133672200981,59463573672597853981112356173369148333886686391015804340804374,312791155741084096270254754956504409721332925220835498642287581751270190200628770208460645954157202770319753401703192,285803330275256584802972368088396667673,26449272401929003310474641363016475,23853213104340875800282311227022108,36348613544294975410161736666749726,252563623901301424001135972225541380896,40891873363218994328232227413596961,24015571418791378817263514471897890,38944732301690467236285229141334819,38944692687610242995666169492970277,40891804034950016888066559675472678,116933333969600480352173641170382078465030152788775,36997413005813749779671864846850857,227315350190566762419493051415436925739,27748455833809861944499745350949677,2896650335486922270927977336381814061734702,29856945013239101721331419107990319,14274088619335996136739944808491782799710493490,265862394982954168886372903193915431731,34888101777375073651259213396515636,2341300877396022094652780702639967132097333,265862475835275876673440246468148992823,26611551471292030678585444024490808,24015403025097441221909818387503930,212690516010915964745421159140854602555,354244615838900884223001227105633671996,46360584889641849537258498448148746470931690289344013584650917881385274018779568277619233137059621196560328077622113902631745,4753995645838190659735691205442,25962762000337853134059480454011715,4753999269073820598275452967749,3248491284690277327364642052937,204715716399240931513455381269547981643,25077355767040749266763210420548608756480018350886469775760334508628152744191396657538134432724482970457018580856956097711473637086829393,42269383506330724808859309045881682,2941499083746621057438617541463,180786691055414826935007816193742740312,45615444409196696627556248896414415425716113672842285446370560687761498813179282484243136034493132844926043550852924888423259,82974762285909917380213403392088845463388429282787340034404256653047477821273997024382331828232829536011081063297,42269383506330724898931301593291650,83125069011206895827269752347675405480982116095058448527725301772237834639012630356278536683303390344404256529292,83124280040963213402362226678839166169062874438531597402563091269212752854483737468694184832195458353366885833614,10147103150782091775789764690833881233360570299592413136689638992246417735776433088156200617676131174925310870,43832941087319781743511,7185089096452252054859477315955414442381407108969292069172217330703264,2996126126580656327900074683122597962148012361259514769325555140285248721734748592587285672451884211414919386105175448550,197402041299875414959802900929534270442,2996126126580656327900074683122597961722905315450226526984634934500533098593902449552322820704227344754847214243248446462,244588255807731550514456289733543238655]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 274019580514671705276280703557332057150522521855068647480116472847607796845202874538577973520557429108631237372350652160191838694452800371017103336862316940464589927808033763739828476149126006019907019006352945527586704931370611805994337694667842536073253553067935968421837520458180763611428167155540234869820461596179954762490339131598598944051360167397259779357648680261986874396934621210306864681357373557891313889672229560067646329370986433934963072728780249801245835305470088413996762128602155010558422113166408497650375083923447010678741141975722956061869446625301643827610477106618122517831444275130498287306167487729034585758398102483662548397994379732339229098821854047714846246614752937332589149125174002762022868208595193452349016331931014444899105699129535217413636032553723902859750970380395287091406599978969347714632415292511172701176263358405473284021899867557291891415475849574180579404600422631817695499794993005437031352440013147321705083347336398012401263724698152846715329381887141976325274773419151855223471786771843242726069213036370655586738114000771126738189835058500077239046575147062287718227687702173159666385292952428521486908859278301893054188089382246691051904260919743067349148900646524175644619918243112767164732879131275242703962063761608096707613623716532321102778186851658293978453830428460759677289028305180338164700855392577805824083513795584733653136302089569115847303119651473670268361035573489206345378774901291707746944500692624453228410486940496656742038921474381795952457754381550533119844611377248127100154266057038145047173492708537190569538635948781387937243898158794782123294722538765624265871616076316248806040237428652346754746546564716122444856462229127029542207452156115675326788794496786124743245411157381579395061882200266881639550548277850382511949755278639861791201826085850648425954532929110576394996811477491121885525196603506876415953469548272920298060832496436256792888473353663030745747501389060644468190569739178267375939928211072219836816935484349292926436689003697034319419752923158747871495268990480633711796538156100858639230136360217863620019586112160041585784735555285901604465438221762064324078230294535719821226061964754898061966067840510934544551986862672176303110157955124010084457009684202849117316969027868095803186920213958756632347451375652220482239249803230938088563429299666802164089082138930472559511466956085101563769216488982073598198214473431868488993311565957133330094239082747346511942372127987435034253675277097915390311365173754934324827333587980707849216278944330032184808155851551956454195697083964616176631768794288608262588082102304428340096396949182956666588614115541864513617036127858311996316132774595928212477718977571802560364055843858462164665732155125797782798008231982220330346188214339078766833095596658075993668120562951809161792253933196184013465031158624342749079232239233634780392753956292724610455296165778098518970275546584376667597527666742861097309996439491064818194535611286756158760064294081490067280493651893629229905472716959905702391157700377659279756738598027922421784122198275821144209196481925242300455896104663058802101334645751557501014220308840117863658596522592120807234410983156756152537971874648847702885593002841527155395916385538257982319471813616586685699425206157801369102973475018852653964387075176802524266626064286212002960744785746564189966731923425101447507450138816364420895087660917390613778039637275174514934185082808531098175670084709304996472381073084268843338695015696325714307522786039293751311191632682875326346698895375416092684516158037550195129436666148171465668509089085083899613)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1238660052585704562474336458211370502816174309706572792010589472979237769595510037922262707709475953941530,36348613616830967290882857672154140,3049095516132774056459739129932759820213431,359057019408000589192338618,82973973315665688075846558647609632319113220059700945909990503062345134369060543064894974457231761420426179353855,36997581374121425610610668426501395,3049098175319061122623029178705868187835810,36997581370494795833821169830862262,680960565339806890616993807155101029612774602660895154842033875234839956250122735793173523279561719073190302852423095,343610791803286033674377261040223231417,22068687892318255800852101250424250,81210161386983176079882215189143423144760652694339186803716581428011578141101554622698586179595509194,54455112777958980427212,8550731804208802558221569387564680633372545454189512670038787650457197144152789665665462252210455508276059597,1426203646406363384273394834894,21905774902143333542426947486850511,23853123972658047252902510973787600,21905457970150020451226353882209745,203386325559850936588295129537867521490,36835133924361464179372770690440659,36672854840491327065958419338993108,26773830558788354846927137632525781,3169277632975053047279622987222,29856964820279730287409215054585303,71783180026113715598324720848911572440,42512980422099431470921934801313241,29856964834787578064609705617563098,42269591506855611425834567785881051,43567665721489318332967191868186076,24016086405474351366305971874012637,3169281252668745956693143199198,2931508511770089520916028693983,29856826167368552865974538828553696,23853213104340875800282303710731745,3169280050826692261144004304354,36673023200336669877675805619887587,42090544034738799311524583846551139308658440454138824859440122152469410892695238859906034528119479154548578295268,42090544034738799311524583846551139308658440454138824859440122152469410892695238859906034528119443121350828465637,42090544034738799311524583846551139308658440454138824859440122152469410892695238859906028482752475285256572870118,42090544034738799311524583846551139308658440454138824859440122148449344704291073902718218739283582494457695673831,42090544034738799311524583846551139308658440454138824859440122152104392409626547080828374373081355173598635073000,25962752096817538851015081432751593,5268813058533514346204580945386,5199430377267353556949168987627,5239044458524485725745940962796,5110298694438806177156432043501,5387812481848380719962680139246,5159845313771883211573554453999,5229169955971864506967905410544,5467009204911340248280034844145,5556111869978225804651614346738,5159874335076400882013458013683,5358043881839388128300522249716,5358072899601013922925197598197,5159816296010221388152397012470,5318272621038750063339484913143,5278658539781617894542712937976,22068687852418981315028874801880569,4991680133381109799695511461370,25962752021863695313028312264908283,2931508511032147689380639907324,24015403025097441167866622859058685,29856964820279729801011660011642366,265863855375866753692341680591165988351]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 752574809870510188922371534943219134855690581378935864960240251143768866268820418817148342007651881473429364908918934003586907153901641709177328901770077486536971684372471018243953123806663339927844204799930973884848963490960956605136866406523180722649287944807905020997824530966767412051718988568407561375530719262492338517267620644125446277918023239188973821040868424117637865102822265647603266724497956947248823961607993699218746881815115728071623980143383336167249233786800357453503337708698841781788593833452278125980119317130119261765263799329308538783405317615026815664937062747485749805374840574238475163315941132582000258459843173505538569732437709343292028745270481665450341049202435152534687160179976433130904951961356585432528432733661247975070417530190793175044384425857740255453499573672295292977569871611409634807993709443418664213710095724024965136094347967318260453697993115922060262909451190382794416601606154502271311143331038468325560455544555857534379846396088335779027204084813228032278380901716309907445020917876674302287016853077250219906289548460838074798759568331811746309516497229904399535079043932494469472399558008757865801309478982387554613523012773210237335573367917060310678216409034875091668484251957351869714026032614283949748618470706404862578833708441705669396937634861226296657937249997849704613320182413079549427360860219574834314926153663198858287594257430697652726740547343187969097891771225867508488510048094335798165580563383478037119730302232478224765091720347598296907661702830501456644329400804119252796432861355498364261031719865801300296642372021346057495408229370856431965741064400007634282312898167599757672674175963752929525754536511630193838541292463405555162464230535695821676826907774935362228832902717430220260912171200966427507186330624114432569757722912718205574519548363099262417634563153306558069798117598139824779638778612152415538898037536020718732733225228727024047791207646789089740277954603264431573938814604223806024255502587393346259186404325655131227919826515751704914480473661165642366788924897489974921999826563283858408474339946626913739438906962886877873410030752598339508122939386494234615153246186928459947914667118963314983865338317653222773616866155815148744941909440259016141119392390323775936656735176022438878539502901845022875615747298549108510185451673754109679060390926393072241443924651962161518267209963701343738323020508081383300506041806602206878199136449442949778326352620287760196648701881350063284889705328608361519657108648983715750578555811697700503900885687215335204448382870267121808551681133056611222921168326528718789629162534163675546589561588000587762844072334391726250028312502505540368518787219898707173448148479311042658362439078714055021808756306998716342853451765035198866314852631803917807181736790884450943901621888938161767136350009067981069780079359446426382242709465718337128061674515673017258581325524860890050950029870065681047267016640262095365725394354055482098037927441791332669388360993984024942057925906693409244444972530822705)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [20445896999212123640973902074781184,15577564092362419610404890259660289,14117230579138834586817363022355970,265862475855098635551324661907005349379,35374988619123491063346348387081732,1742442458415038590910637794005344580050437,1238660052585704562474336458214085815538318845061552743686353957140533921116053591051298981927462889430534,20991059131033787777540730226485266119633657215711604657805785659648040054839052257053666961919319800379127365965704463490570,14274088619335996136739946431877354068587585035,1341079759528382104999911124495223493215132172071476748,8141604095638547941133592578218770630427721709496811462157,993845969037975008912787837884496346007271463129816590,5659071313057130610650765267444822151402063007564586164787269628517300001769180660399805372548183306045820346599387274767,122047519106602082881585457265569086092315010899472,41964343434077515671559410883274785456875522759202093493273469692433210897,48552154674371923910162,14585821418766692474022013526706039408400894123349248872465138250751643987485059026558147503431187,26773830569670458164952863059582485,8762595218031459423623622881811990,42512980422099431470921939364716055,42269591506855611425834572349283864,43567665721489318332967196431588889,29856964820279729801011659206336026,38944732301690467110166838530055707,91714892801540740355956259979051239862490114399772,5665069926916418109239340080740348067630390813,4728297049178066305686955455784187424462183966,1666118846724368421419410788357719806025257,344805736732580243960009390870946933216529944200305253248533480670039182619666113551637623363070462106376694881427068,344805736732580243960009390870946933216529944200305253248533480670039182619666118204016777879697875575838927820529324,26611363294734209913816903898603223,26611640600556564756721445286190950,81210161386983176079882215188259999612371460529547538053345122170097836192663745143637783078949199756,180784175838518508550489500568850276239,43242939167307185580800907216592785,8478221264718500142574252251906324247482512331285354531188092719385981656570336337659135665479570,3169280043742926342063968493460,2373971973440353332822661843203198518173590,24989711405600417246976269611573145,29856964820279729837049257687162779,388070205934956382462779294,26611551472500956498200064340238239,38944762012252443301253734980394912,38782482959815115313539482408296353,43242770778445114142980012639428514,29856974740725743986936148138631075,25962752021863399894898354881601444,24990355211792098100055484337364901,99063209894,180786690887057399443330880924664700839,81320599337392909483314576632380500663697630129679780932685741038126997857662321959371680365957133493778329477032,4714380351523042100796253970345,36672854840491326939714692990803882,36673023200336669751432079271698347,36997413005813306931700094663303084,12176773166748799625150492976980727700895408047,4516285767311230720409042427824,26936278024266122874649279373811634,1595471651057511637145781069908116348316134054427729843,24015403004543193477223899436588982,265862475865002155865607708504244789175,343610791872621557239770770623390916536,116933333969616434252208668891460359412122296524729,23853123972658047252902511779094458,4516285765835365080527230214078,29856974723800044570458016686972863,40891873363221060705883835736956864,26611551472501989533882590584610753,25962722369331634455210688206872514,34238985495091836323404952289517507,14674832311350566073012578913120812144191971272,204715715834702798374653448307358867401,1907786308513551294499773463249243968512712418859770765763420573083680615625717753850987428057671398244766715010552146589866679967690,43243523518530599723453031593025484,2824648595313297358520396930014797276909813302888900634611986273673456959758404824180954024366945954487376837958520905677,196214311653608058833038974610208112332060039356373,25962742190879372856670636689334230,212690516010915964745403122748622675927,265863855375867962913309200400767262680,4991683760158784831759117426650,25962742118342052648240021454495708,116933333969617100732574493059120497116948065427421,12177148849113675749581782675576498405100330976,6670228798411354295501745248249089763760267745608138334177,40891843652658051479112226635948002,34753566459996380427636555832741417969961038425321494710165482,1529966020113867289562653694375424157655020,42269215117469833962630544577699821,2562387610757402074276048503447340147151929095181534044170955867283660789012012678819616896666540490486655539149224910830,38944762012252443301271327436414959,1077386674576124398236226369938900583570586977319373177379449322345710322463798003692442294130572473245681,40891873363220765215667701577129970,446097317110909466358947829,81210161378834036192471737527943173488579269694015609783781570921910017817931133584736169366483214326,20445897042735962354718315838480375,40891873368057206688117553503117305,8478221264718500142574252251906324247482512331285354531188092717844399678401752145359835836293114,40288013329350044786683,42090544034738799311524583846551139308658440454138824859440122152469857021940066364954484464541017577412626587644,42090544034738799311524583846551139308658440454138824859440122152469767818957943014466133405795023176906322321405,334985658515652789990601837771732262910,103857689066296004630471642159455221475751278154542705082179583]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 53114271708940141667276518563235716982583975808784527327702672016916385478899295798032912649161418004796479527145138388703866467497712675517707402800231765417343058121311043539265597587817985487403081463531173833476218464272290102131370533665427459100123630686970309508033680977350112048564971341348881331673971127474445551816220168550126208963523808815091719196976792650425795625750204289455302257989639473632292422817368794772408446273318072026268970171386092172950053327218945453190304761061576636661761177566611778822886486846366798616980949223186037011705772760499266378613770434415980343312103806301259965748491239426347560542282371069837614168996280546716501069712804668468760384675540928195607405065199654081473324630108397430477825375944949089631015709218069036610198484020943509636019381073659414626056722137697437392881305477567661679582371952428584681202746983760539545346437366423898880569868781392008409320966474090047501909308835647168786552716286193572057187266252237089137218949547863519358743139382789465141779609525343729502087248206598714560234072752882791508240880095598739910021664685125837943009606086702221391085170136396619613670260736538910025471722233265100416252480831400866784137094491037942193545766363535825013276951508406548132124466181551332493426034226994269212883631507385380939609100491099835867139533828032268215341562293497657704184634278031124051838822420798517942418064930760171767257064796361586575903952907221539499493289145716308000357543951017798135334562240212141675885008586453689279213239047871927390236859618420973588318058279069996026044758919897631725951494967759179992627436570241469368006666328337438644114161291192802339623669901099232208517888700123241056599773701457433543234959645294348685070877244382424340936942733501968944172020218248758577928096542707836750470426134910580515903348314608738058000568383317341005202290929644148167378997086942482409912848404042822394162296951435820165342439255135694217119884412203241239866765043366648852240284297873104179677774703387379377193486377136656197710037053716890773329436611255675608337652987251362968679326572627142960585863103022301768289799485968719713295220759553834872714595481285147583046560853157156893123516216427118848041514270098572248185824719472006951109964346757134796955767758410525752553561734537044828002615664307880781135412285034926038104346872946998903331129568630237402304462222192728337034353427851067060176261709009692681378610069556590876044061623215963317859948924399257778182758293781711778057325671684193775669827889256733193856220811951833065169639261177066682795347945395382298643692162176916530519956564094558708847723489325001619954686231297693986462033216368515982558645402927072003410315411351155545779538568115115006114524123054170140998581964188424499921254754368631681899342709733305456435305163983204866314177833243292793911270557243608461367773539516025964946612805092535286519266839362413271580651370856751435932560480471863534410566886274495902567034091088508456988569719378135066725824382077078901956491759302160344349014383755756947807780382813920592184614114001449464956331653865286149784048271665314174516055338183461398900992426076947128585931453306403965210002758328983901766)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2297891170954439507351533887492,40891804018024022215649638399844357,1131140548388391699289604984672543246245506469253004766217049060768841327372121866381583353969091044024327,252563623901301424001135972223662071818,344805736732580243960009557914362498281981734429487371329545612141363144774418169390699458659418688701023341728866315,44708429141981445679439554568021034353568361403777974705284047645421493968373415910690827443719193265956767164238471041753102,42090544034738799311524583846551139308658440454138824859440122152104392409626547080828374373081355173601050992657,1708164923426307445818171819768759091309597603309595439688657184127538299216178482997233975026083522569686706113209608185191629692950,42090544034738799311524583846551139308658440454138824859440122152104392409626546512910997113488856229052619530263,42090544034738799311524583846551139308658440454138824859440122151373284664697061671253270903582266885405898022938,40729594276931005647652808820367387,45600675622578395652127,2783042760341585984931855704098,42269215117471162128203851665416228,36997254528935653899748888864333861,3654494503766829551582275805222,20446451664059604868956127637315631,36348544258338844324355649970380848,4753999269073784573876480516145,103857689066296004630471642159455290829407697806589199626084402,38944762041267400769710189517479987,30912432514701915903784797619134517,4991680133381109779898933354550,1227449572368795035296191317060451041875642745962431065682288025633020151278319567961563473374816002744375,244588255926579839505733129961919258681,289791500822561956476607513468725764154,48253119771937337701506580932526359668492231462474256200176053661404908891527943682557635743186941209338557079618,232140616978426982589833286,3114405128404368115794575498863620751041787512733856768081,3179183572912907672899575455830,517868495836902060307058383730722469274446092082192473,555406625929409567760572181243700776640602,25962742176372263093368073793871963,29938094473203659080596152629403742,47371563053654512607338,2941594590952405942802891415661,13732465152881297704364014811889153839608921599601142276206,285800165773683075890510620397005119604,1742442458415276322546730273846432054681718,212690516020836410021160769756261556343,2248360270018290800717692248187,348932653486757012514218377358037033085,42593733671128260689424696788295807,82973973315665688075846558647488297030979935090330004401938119041634127730708619629410964382302793954547730587776,36348613544294532688310568200708225,388068877769407265973051529,48253119771937337701506601325936022819337827146589613751011992897729135716016312571116133464336917456516817199245,227315350279702071877889293716518903951,25151990502771690035364911351898256,15628585439343012204542144210937806590056140135299242113133941334701511603204875331615158230352544457016036072769766251077750557572702353,2341300881290383397510003649899393648599186,3773497558581160744200061100182,27748782766037111985915519268757655,112496207391879945482244676823769701351642450470757402611753112,344805736732580243960009390870946933216529944200305253248533480670039182619666119533244773664613748515696775620829338,2703769857682865580741826781340,30994037657491742942425967004426399,42269452840646544884311788559409312,25111423198109535113332885581654124277511383157483258131882152,138253748573827632040485981406441775274,2416733410593332912086616514731,552514816676287322310942892,446099678294150901181554861,3169277632975053034082530238638,1486468365370321746775119793369729260953775,11195665625187754118371030811754408379378933937,3248457433439234608620227502258,4516306319640423952865722376371,3248491284247627533779473309876,4991683760158262372412042158262,36348613544294975482219330707955895,4991675295168948019971099369656,4753999269073694484289868013753,1486422505706640579242003248976725815697596,117294962603305992483205987340398834979784388550845,690804603644669263995454744561135516528572144478098897068356642452183622671526056740993086260952440820724466112897214,4549891071638355204385110300131858758770991297,3061200655156341463227930959539625092276994495589556796377400973359221149061402919135922110510426681085362125815481454554990183030979,16054312505962318155668590949697606487190253482469447651803729356129420048959249404698933938200773,2060145019929749903983484870854,5278679097571677947133996212423,2923821086490274352327569886786342701539528,4415972265571236923769334239126186433024467145,4549891071638355204385111628441567045143863498,350926333013140101358080030046031257805,21294430418506025786934206514259845263562551551954648928952526,194748884720298308927348689736665649560902680289488,26043871814793216247707131812815058,26936109643867417779956117622104276,14317769954312973076377648522259798264689828054,8762912169371864912962428359254232,388070943804739122054144217,4516285765835365080511121891546,27098557114180593920217206789447899,4960840836851967364438437094843649439091795869446513817643034909712604,960849642111833397276346339593834567287377904118374633,4179560028158991884237173530858,8032388858218151860399957738627309,45367528243378641192497200280960829385933780063078359329436107854544385904918955777317980725656592461145545128592683395293422,227315350190570389196951915093632983280,36541956938209240966662420811063165305217582473457,36541956938209240966662420811506031286971317461234,1069699889406013868998261842165,180781498580257865092398186884493484278,343615579006593158382684746884321714423,1486409877147907927196495103754901710283001,36348613544294532526174381055451387,312791155741084104200540685608748149199962705869273129236113204726043467741481152906065027329825168221806414274863356,4753995642296361760984998617341,36429436197759979185421415882825986,1140099527357102916129102697796714837050554254685443928758456429690528960550612837866136692679017888850181,25962752094399687247816819125559558,372204042496676520563914927684375879943,24015393153007870083274670648598793,22068687872975442687037827812204812,26611551471291883068604057329115405,3288099321908715335158465962255,3288235946022119232128468525329,26936109663210968817620531005497618,106066052055261778236043557234572999429020523770869550491705620,40891873368057206742228918483984661,25962742190879372658496854553043223,29858014610358743706307680377807129,1742442458415266419026415990804232861688090,162922026804304582024678341265604980660350296234717513469105643806,185630155584802529821156445478791077754420914987298,1508709613137665802145415503259554294069479680612376868,45369000936456476638830625212926950304226180485555020469144505304019754456501404360084207940158156340581344562862624329539881,121319087369427323371008308165183199401885728612652,12358972013249248286339006447249670580376738556513280631090,265864828594789900267209424349298172212,3307908780684068553995091124533,204715715527662235232439632857025093942,41216391921714895130745019278205239,200391847885492317868682336617615714475441218215782760564052929834407425906305255017317851706187755725998316505851695678676377912,3248459852176353591022632313146,38944732330706457938608985564258622,2341268976410901087159471533793017685516607,26936109663212001835288658742223168,4753999269073784576075235336513,278644593320595867425281739901218278747926050733860478624069801983688388485443,1607513326817116816081049305043037523398722384944013636,3387302585072822131430645244231,356243407552692432836389369606797599054,25513157709174282682218376104739414928141933905928956340707666,24015571418791378817272311907098963,24942182574112806016535927102084763057045329491533917333376331007462271335443009060730804492306845795637967719346343462112531196057592152,36348613544294680118145767288316249,27098388747080072859314760584733018,30830530399282434532166224374571356,14274088619337862504674074154776337211437392227,20991059131031232269562207427156900559953925169549859940873651193501480340635415152594832037515685446154496678733187261768036,19914727835089615319950699802638655409676225170398360728209165962488042728132760936812,3248480404210452950499029426542,312791155741084097911393689663268725838676992018300731516865499307186154932015595490271946725814061895851495611539824,4991683760158820860556136325490,36348613544294975211974764958097780,167499604147192101635728553459038298486,167502930977416657513635124747188445560,29856974740725743986936147869999481,3308016377443467717804030370170,1436883387809802495252057380849227395329079370135773564,22068687848796336359231651895091581,180786691213871154472293705198686740862,312791306084559134549379639474901594213177410978009985807729068115603891348495367059268180410305168294354643297870278,2562386379444708430228518006578393859794349350733403970174707400512684560419221364495851351531530513640322817383743988223]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 56014603502412605158053707356733980941836513168219107349312377983378501094611219142674364230194209977506399907688895305379876972932027647374685637312347864969065982148064940497801270570911207190308557674187895868859493581839910264417432566571045171730791698390984781849716193355405488546980407516231525088845099247025596026741847528655230869031720597524961716417503802125252423551192478346539242672919589449576103135360783366333697536551986895980333358490307438304082109275709817241776236552484741199094381903022925808407129731510002000396776240373416399011501882660169662914337321613525167780822071711107639851050523710728462113861570805926456844589305369366895272393402433244348379056766846339160141309973879107712741017539841042837164445996906751069289889802919727856403305698007901181484934641537060804114685565961460225983642666747379304681428281335604719905679004860047231775180147175686670878522225607697554502371074033147494457273070070380235295929645536130574039944235154184479430991079819263700046810869230925504759431092502347695346713136628040467955314640642373447768575452556650897746342062060677347776141308907639586849775616087937063550885567835379584131125075300179170647612267782046479380346970969291024440889624346792615819373274201577733198398047222451025599398312766714880855193903666347138315211314636132783367723991477203011426129921046960599160013331285246451551732783892084835358202504493668686999555906880210044543832761370662593171288965177994702482504611929128212869408248855128706662030271226098491764680046933154778942760134141588023409037363782920841004033587064760593823488421764995046729283526154256916625864743305360123504624473849060331994364080562922290382917930896662702805417177257852951801097897561817795974469245763289182357584931576031021732220394313536265169382189708908176097741096837014966068371930476681429346838828929438324407311302420908641258111293235983324410694114314805668668282292676674238705650928583494952175527851795075469469686670944818984486070639117746766642464218698217520195679309388113475063839322247151785444866746627713296292172284680326826972116661456111308799463236367827496316743252984321456708394954096486711486846437368468169035513642055102108974021244581895265122477127789120866863031475223891379776654507714153700646092556705676131947311456524795576437270987572224937352190394994005786560290935445892074493837690181490335957324117031488579181283404115597604820234373574496769750681608622302755720066773699433383493614762511795940303253809497257711162724959713245220529320103590360367581874587055233961690875222463148824332876264564413831195350713807097146869126441672283796577543765826143787983312793330904837191159834445010664294505719652249674288603751369262002802852577417998015783259477822585703064331200278762943173959960624398478198038052001664738951358365617514808799287998699224261385698380736641393313545109427995627736630844936973767766851537197880611685905793211125968293469821385232423410156800195894787190725876759398499375936350975626604422161174260469175003620289084008467090484444601679091250462573151513983440466755348714517926313375203055087421757629282304340579463372909090681384234625335094287911724074378515208335313530382804492229607718175789547120347633173789677422720953916675019106800899780217995612617902531463870350895349151756161992296237393144123670600773638804580110395629576752150520495278808904157865289911611328100443132526178540149524034146270532072437035440084316624708906445407584189258073883503208110189818637306130303505266678084433339193513758322584974395828671730478422634858315762)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [921570136329438242433468261916099306944085352131808833627187749422,14274088619337862504664399796668290998189957685,11388913144943992228670018991355106645942786587987312012486029789922810272498140881677953693538639532089283218465115462107058204178084768843468743230,167861352789485153961461816754755784391656227598165981098718372420,175401428183101427229613827673078337083423846736455,29856964820279729837040461594141258,2896559281503001531221625884028547244302923,13070103765463135331502226614322835946057890073998031692365,289791501060241607873256039778228806237,29856974740725743986936147870130783,34014232647260450506971616765847073281657789413167633436292456676602258018,29856826167368552865981135899108156,265862394982954168886102676221156926323,121319354978374359577964099074269142554329829450613,26287161677905389636427190722732969,1677031148742571843706129654745170036007851,8478225339786434884097832656104500351038455884848321945188079526963812275943484229652086077367270,33207904660844987032552,3307912409379988781548408611817,26936258217225494326579274665305067,343615579333458902830439810956124038124,109644420801013191087512074788746578696113282207785382452722122995950838861896750818649122651490067438,354245508532341465924518042068999906287,8826045708227068407298716976153978890218122398051381905365058883270394303772017025912308593156556864117384183,592316874252762988967384400797833348170460086089188864722572661429189695025457385393660259612966962918680124960383999]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 58616561451268294485590640025377358149211763832636876282848763340272791674624294666802139272474014481090120249757051495377772561992027037984324542382197612943152738781125383258790255414755509397951193824396198161256668045738260624728186623870065707210823402754403757402563128056039725801807790127021508709033062175717391889514570608564931893835178901225250505158312358617098160293510798256100469279793177680371559673314155062194214588859484108146676224374509384528162517244941717217792491762074765278993009866666625018955743938145779013489818844220364690053888453204837373928802686507471765097459568832084077491792847168951832311124395136655190116090198665801983788127504442741744240864342116115039756007045540086205673017786550200448871335302508565590490865926810039292689143757514281265780454411901128465546953782735345183633105151360795600630892483784765162053570654918139662107875849084175274808052415051270577627884677528426541979522436037292132717936220152973201489817006343300072654399106939703057298335007701984251410354980559952030506357056961191316489370686419022499840516740436034741630501617556110666711156154825505799196763791133597232681573457001060537814193351698642574637629533947086234384760697443085056047223894199481915893535437716706157369121854680799877143558811846946001230049626148962048234163293257360853717917621031736212870074567084794540742846566116300210874693419742208450564458978663587491063498534390232828791372160981578873427371091551131430523794223847508048097310758920433208457913571485773468170464744990603672823468070937955109589337415437659009794118118604770311378480915511519852496120713257013848764154913130285680814252818024838771930714556807518704685529018235273903213480097907570589726066235690405200552187000204958980608102387063065514856504723695048078691553407391413163546201045544759777408990084225506503831693984763463268109256549464740063390872171929444386661588198354267020113736167985816889512388686211406817874050415344141946635835380554110513981274991663501482580884222168030177607305058966562711158633471632931336454012630257683114985448385629152318287474529671505689774922996905068602880105462970883942818117847747914867201446382997224909460975418237851916279892639470441647030050657921963913616778064213381302936222568254843854012362460153051849746779550906825970461861824864395977359953157665958756630393584586842565630323134169424326192420192219528335847197067648100377148915124176510856168707445667720013274268537066510232214634168798013038412141909840116433433957859732904821031485378038012216437956961263317716555527021860636603519686772564157565147921587650836571556465635763205654272474555653769585120000214465064730416410689340884882731182383394444403481047507514065377467955201065228411500049065828745801888688021907890058612141901147078920719069985302794411285476648298885919152419913580813843434342170)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [125703770752719159187607211191646153839816340677635,45615444409196395977355914459962607745568061224572415260963692211696764450808083331910718385879971846281539215068891982177322,252563705030939839641123597313348871255,46362087839766204808273571620088027339352935781729166679616469137634332713718221770847531625393416521103765214844835382535264,4852118226154971676383290759894871356938560757725914784876725125045493747290421413814743761417134554956309810017120396386,42269215107799165185404467014706276,5659071313057130610650765501145812567666593817985047132636306173964446129170684287136507934317177627280029551258603988129,40891873368057206435948964282639526,1043790503443457346019522601433910186345143431944626659007469547145598615084738646363465775889206332204202,3268310416200443119517873317052,206045106109543777467506041562559915198,24214223689229844894752923016278030801221367251304286363142676361690375369311310638561699525937845767335778845069919081295273106690122948,25078936341766727942227649737319792471490903249320261902278522534977406050535015876487647211592681314021407325415261355717376618170262730,5516518345920857878089835914446,43242859928264339102089824987948239,204715715834672573900997509266607875280,10348721929557946407712505632402277769360352469,999812544253927809734632836563739448069161348711425238,353595011656118440685056017081438381271,26936109663210968799601725859734745,29856974733472189105285956805895387,568963797815901824351996104274875254664206262418551802427113331069449920327268533859379474547962120611037,40891843652660117640569063149839582,5278725039999900685954051056863,40891873368057206489989955955893472,4660951431707867745091552086219778086209177701732776365482912408120933748650292994417075169673421226892174561,4660951431707867745091552086219778086209177701732776365467938592158985126991275924354618498418038386859287778,568963797815901824351996104274875254664206262418551802427113331069449920327268533859379312398581641618660,568963797815901824351996104274875254664206262418551802425285472768219484849155638584928839315292944442597,69453588600573953167968274447616608235376741017889624319492855562526549195210200342992099853832660198,568963797815901824351996104274875254664206262418551802425285472768219484849155638584928839330688791586023,568963797815901824351996104274875254664206262418551802425285472724661348041281837888102681758615545685224,568963797815901824351996104274875254664206262418551802426747955660117195327894266739120822413634104829161,4660951431707867745091552086219778086209177701732776365482912408120928307455654518049135406932053389083780330,568963797815901824351996104274875254664206262418551802427113331069455902421166943239514434759360860234987,4660951431707867745091552086219778086209177701732776365467938592159023238616371069460107216407136393584813292,4660951431707867745091552086219778086209177701732776365482912408120928304132422259401659755679702318600791277,4660951431707867745091552086219778086209177701732776365482912408120917415096680789370829222840185077217993966,4660951431707867745091552086219778086209177701732776365467938592114372746893534661881619748016659203484656879,4660951431707867745091552086219778086209177701732776365482912408120982754628041592695477682542174202467820784,568963797815901824351996104274875254664206262418551802427113331069449255713270641399819510987767773504753,4660951431707867745091552086219778086209177701732776365482912408120933747320983829373617475656074333270418674,4660951431707867745091552086219778086209177701732776365467938592025180655800092185505402860580546113716724979,568963797815901824351996104274875254664206262418551802425285472670216169333931683732339268959260314281204,4660951431707867745091552086219778086209177701732776365467938592158985126991275924354617170216436281947301109,4660951431707867745091552086219778086209177701732776365467938592114383636594214678069127882031910301122798838,568963797815901824351996104274875254664206262418551802427113331069447926485274856483946607180710177514743,4660951431707867745091552086219778086209177701732776365482912408121026310771007472818800994329776090735813880,4660951431707867745091552086219778086209177701732776365482912408120933747320983829362736848005534499534382329,4660951431707867745091552086219778086209177701732776365482912408121026316752533453850922127249018076075762938,4660951431707867745091552086219778086209177701732776365482912408120933748650292994417073841471819121980187899,48102813046639812374921654174331842098740187792830681089050573672346276133012402785753232335840994556452234437884,5871925420732398971548053488077617443693870578533218228570654542161592018688374358225226679991944829439419645,3228125138764376825654134300640267882273829833923534352232466837699466805916775303309507761556661940832818808251377362174,23139521292806531960999091650681219292445190577265873998741391553932959414340852319701265068294027554029776219015683223168255,4660951431707867745091552086219778086209177701732776365479919252767680059473811847879672222049165877044159744,4660951431707867745091552086219778086209177701734383426138788020812764930495487122912504969079373485561718017,48102813046639812374921654174331842098740187779344123728450802009387761817095162742581063007418384124082806433026,14901968528622934979181586676184533502398773689577954239617502619129020531587580814263106288331077870798172785781872870461570930048083203,48102813046639812374921654174331842098740187779344123728450802009387761860663933455590406408014294388042369180932,4660951431707867745091552086219778086209177701732776365482912408120917415096680789370827599490662397911344389,1077386674576124399231297705227869314384746860910884315911214473546380455127838717548715096177599142012166,354246563187936337726579473214343554314,25962752094399687247810222055793931,69453588600573953168116514557973401622128919758141017837982131208511929021116956348117156992527738124,48102813046639812374921654174331842098740187779344123728450802009387761817101144512000543692339637909448808310030,10055266896298289408726190801108626738025931945069722511565067796000454019898088263898657807175321462690129246,44045416305798143902853413267217603427018488676011267558618417934218369009007440121491170590957648354587755528995743067120991,69453588600573953168324035692903404241114600882836275697837913509154881719481421736956338804554311008,20991059131034238697716622802464943482593218246565239821363076596465945201616611916694874833550119889613845011591326806943076,244587119963083185078099521256729912677,2923872924840597328651607569360796778833255,993845963730354090202053799082396529768055569584858472,61873882743110768079272929775055310440910392639517419519944041,244588093548454721301092959734627476842,70273907754918976570609226392355066661813422539549547601652717889860252821934253968618603481367946603,212686865177187307444816906229660820844,1034939616673148789562723712903381390507624009380854019010817170160764570234599063835660887405,36348613544294089822331010536088942,29856964834787578064609714208515439,1559473404317677024564709586009233000475502873747236208,20991059131031533011401683224435904110810509443328604395044451649326332674584875928653007880625613612086765386370078023460210,40891843652659822492663888360482190,4660955911744899035613330651471833271241141840354807429164229560106433407929941041646528524324149765444052379,1595382863628683746732840535666752228087485845148378530,43162116575506549524145321444255178,38182550829014213066626556435875388256836366156961910504639244691503208008051952542347742695762944483162916496869,312791155741088584236637306568475849438587218097496807264285844447808615258180322287782037022289092851259430110602731,264596119242419850342838708078596037902292012449537357477057122693724136098698837843650031,11081687668941921245804363844276052087198529117980835398127422837477499094593385090115373260449272,4625251086841281859852690204154,98210310069426398616095150105274399805984931933604122580161320029331695133394454509272814650082828738848613794528303519605080799303280430726869642487295]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 191680143671710754485887790548818622806168298507575586695746554875397307807275035629565343954723434196491777988140976621613737420076490737324691267838822102396740228049400379765498658227941504066813331768411463751822561274119756462348087180856892320307748187067017167390118093828485653068513742438517427569742251239810521465050588250469635283859341778242122927999576242153493831154031206799071895602961446334219546704428272247474585782346888088842109029701833533406005541724617929747699743096408565712669734969872046005579065369556763208391979641094773986742360658388708926124487863033969366788515435290727929759144737911559997004106184040857080460545119103037862318778773382541488952652164734326166059722417594035375503458448686778302452338030360208511976953725709068344114755932509462193124487142142608685304473366061874910496117295109381582085354825418377345571371429899576328957869152690245263715497578572275972234905190525478483201437176205524891177480697312721249745456118552793377746837237373959142125667053382541637800792897842946885844069623542062604940897913203426631572641181845706285897466170130321702423528635847506093429486987895806583017785064280457032859421120107827899045287524316421853725168121442019112875674611430792685502400006471599353996348586175206895359939887506733443092496959808323535858881208193196645175089092802346369866390124196240681398688833149345553209424808943032129156048760615340571387421607388693797798102995743627119115178965894240907436856041776510156107655140542018186049890110873541511208247138306653427137004893777604478819106105637740061822131799570745871702301108938475080774915669971334968853984792549017778395144408221372997443127870795290096300665249789420995649882855050433304795853360983449489900354420836210595840449847675073338800471750835996677031374464604766811400063033273269526056535933228840991730703688340462347455825226548326749165806835286583289440912558610502660528483452473854199339859709192294976579977166163997315285692641632635981999228418595654096882556491704287922212543113589243447609238676614156789056613699773633805876243684299125590240976105188661176208014191926849033809803369617382209837002453662821657733231165022336516595628021061428529860868038444406650924929144477960632920275828366166919114016003542928402160872325730030234926622685968390703510095520463152187906643517917213612359414618755361860953509230418045503432944488206991165503443475745748732636479958676441023593414428112118260138784891640652767608946103787494848961228836472063349159236984369916502843885209114034230803711016710789649116535962019580792032417453010801785318417227300697522482464632449469602948235956563623136375138042860430084409963892652550177019235493908119232526554438105312435961541600185998162726835537169857003212626232045945029528967402680210587913835601401999007962241823877380080043015476505004585568575947795318407926969857052505240354324395718508570006759896830485814537203088966109251187357705040997270567535791227292235764575117796869758446340418898425640273532776018819139953633807848986458634305791697001288058042019049384133743466209211496012389902448944408283950311920960197222381417320213816416935389)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [38944762046103104120243892710254222,300349757493064645759133734870843357179015645113675633222753000085522246379168,1508662845085271205277395415059568945777680986986391204,8478221264718500142574252251906324250093884744897104535995267285494450776363066317500903942366886,38182514128550852567789994690312422093986159561462374064133706436702710872399246565255408868936152400348900861644,21696115886713367581569410883856090192613504910596813965338321,980516218044207988565208049362,44045416305798143902853413267217603427019277914895128712941913060335560288652162001829554060969302507781681748558322828683032,568964071289081647681777214413275683845813387109073455641846998431754304062447700611578939066243969296169,69453588600573953167968274447616608235376741017889624319492855562526792584125444163037171824195643179,66263317115045150140204,28234342320872701009443107065669421,70273907754918976570609226392355066661813422539549547601652717889860252821934253968618603481367947054,42090544034738799311524583846551139308658440454138824859440122152469410892695238859906034528119443121350560032568,76360477402574574073269235649635690832427576428488910140609157202245871909633487236134142399754539203518974240569,656357158089305564959227395832621580247227596251917695491749464162534587655716750482938961615747800488408228609238845,265862475855098635551324653110103123774,5084117238639342385668598464744172008559318739506641820881874607647773149782535383686625002497626821131218234980171884352,360836164806599620513729108941449024880997070490332369874717166665586966935067089972818687236804338256401651700968177732358874953,3308045404797508479761575782218,69453588600582905108025831443392711671027191113843987506136167007405767723556865493694106013544851276,4991683760158766782167377422158,122767925149711262937696751333489776409035989114463589578248829082630480847738343681568014277481178965,4660951431707867745091552086219778086209177701732776365482912408120933753302590979664279396509021053699336026,1580507336640417730068196340067532969695440637473924955,23775039039284600272169430545164982309942830947,13384328711061180552674813816985666343936872829523631689369927346351645391733448717170231329531748,8478221264718500142574252251906324250093884744897104535995267285819276340360752186238593705027430,1069691426925276478632840243047,7339764534966044738978980985961397499400343325789805747825662221122206664421421601562289967114551717141784424,4991221952192211511089498264281616058428164868928756699735293204002866428795175894774349684062341372366137193,609280023460963319224792268589064460257344344351654870573155908691754159501763743383609677471907280168810,7339764534966044779720696191166787792972136784437800610529650160521159619028232181629044955168212422827812715,609280023460963319224792268589064460257344344351654870573155908691767454296750291752491575201388069758828,4991221952192211511089498264281616058428164868928756699735293204002850092584649171196506568952879937661020013,5159836853800137316764074813294,826535263452210327648864169804203555235143957583415875458454851485241972547712393320427473628663094814575,29856964834787578064662482176485232,334955235183481624156939630845911029765271769958517759051624627627552618780192032679170219250858611891049504450914161,60127351070441838501715812237177989867275479976807006840223948661716861831509600161391314859347859289206463506290,60127351070441838501715812237177989867275479976810298652807613203296309540855761032982581592180623340329578375027,334955235183481624156939630845911029765271769958517759051624627627552618780192032679170219244812654555345457451738996,60127351070441838501715796322652203201915063552644731010584595877764640621756032376059445212072215945686697486197,7339764534966044738978980925267827765454929661615227354266506276672337241027685382077611382545203715555567478,60127351070441838501715811741372478362688297277885937923418300929047526659833467046734916342247919820127430879095,334955235183481624156939630845911029765271769958517759051624627627552253404782699953440668329650432820294590467778424,60127351070441838501715796322652203201915063552644731010584595877764640621756032376059445212072215945686697486201,4660951431707867745091552086219778087644794868342976938726015110890569990432747754417197322731118626179491706,3307929335227123279076952319867,4753995645838190659735422773116,492563259969059541006055929785323342747142531300441610051665384864934266746497704751563343102077532879163842977965949,609280023460963319224792268589064460257344344351654870573155908691754161043236781618482356781317204584318,297767842154862019380240144239126161279,25962742176372263093370275501614976,334955235183481624156939630845911029765271769958517759051624627627552618780192032679170219244813687645075578344810369,4660951431707867745091552086219778087644794868342976938726015110890575434952159962470847609404146944395290498,25962742176372263093368073793349507,38944732301690909958125397126064004,690804603644669264542834854359761589718055445350349090156362822382864884798617076564254654984385987143989945937536901,394058244478073342975358190996126450472879618398868939481502299523860694081637610267111627489210650393761314748082054,680639843986481615771733548460894599686023,4460688102808745235149596245723932246663079816,4460688102808745235149595802857950492928092041,2562385147830960970405542898822863837885000631048566887313678124059601107853812894411914866038490143981680923531938998154,226114196687089681102500313168478868406204273623844790948792222613978496552696568212853433776584143733415027932806420098218829708,45369000936456476638835109623925713986497379673380155763084226873405438307205154723392584146676923950195399650638297525495693,5376637732641374988141285799220898855837217855958406684401662345485640748169808890852113694472572954324628110646716770190,184168653947468969988454040925238543268977158268815,11539956796951374467675471944742916637682172501624427501625943224045663018136800523033858657480465016333223080714313357974836008584325012,1819087955154166867575877279807682312304537803903558867140808425186648014109812111116101841837289779150167576389388778132515982518165,69453588600573953168235096512860779404635977406569758454293789451601600533579657964591050430458472342,16988806834177716316716412946146785537328936711000483238655560059551641178988279645333979851237271,154207973622649109478481197839203608472,371650791369757827897403438215098340435727567857890146339980995680428783770802117362859033462263242398542445444874005730404968345,112496354532402129203304231190930091179697918961329848215578522,360820050377098394852175161485046607274135459233884310173134153510486712594498852469946436970499839892021630361494067933937248155,16764226583339792037987709406264332426188674007430571018324546416041713662747438067886979924648786851551154980287755184441814699013679004,2902226445225170931660717053682197175838624,60127351070441838501715812237177989867275479976807006639356693129343077388764338618745989544072485066357359093668,20028078284501796783158196755610343333957838759,298447060042296469921267352252467259304,1005714842826434664493459700486170951489574826071129188906045769892071106061550593482482373211085131065317,8238815992434152771530421866293772349382094794880962231867308460564655953225784641326896602740095176258201574,2009098880077712182611919666799948358330347,2490030698167433425861672599753964647091498619160526866726076936289520096718470096819938626455904570873977369418978188697664420423679]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 320190555619646490298235352957772254018650884169063258944423449052173401481503066877347683538554752090999762024317095277068241645305941426837646408409811646949700294230982005438799511021194725167661488594928008605292717844213063165765856059203348573625391515448716347175729957646960497738686166014694169297799288507333887239997859407758487528738232406695146785297991930078981855434383807018044835042211246868203458969921597096039336770940393853081877313390499200655867141591338199232936027467245127325792947279948782758477491576772599441176936526515933261147069096660272302643536853239048141766862512585790487559123468150074246859723829263248628028007648758364462627045973309685947298073838246179171690167600049359873311366297322589725534117173059393884893276081542471857935470258242427176763767195761853993569451071467376790607506676400885990686122616710368208808461748074326161936905121295751526262369082243172547877473889628858083115074577593462285872654573349219048380566339310689333106509696102836301328895299491421856445639847965683187567198354832332536761371036285148780367212722268584462550849215730916470653641332644016865779568543056457829383531435746079402515495187934907365943175092193474605797474136809871717640517821237639208165388303874911245014851521957136779291146002917196513202061688398319815493642690264176698104848315642260140655120900716502645488213767694723050226605912030412355818247933599696704637579583884099966687455963102940408905585832614707991429028862333637331345470258173363786687855009178152177418933378394194258106126075933397027258485373293582810274645330995136264036235652219387093325519049641440561308931984215751879037036825919541044196910362380987919819569675890324880555564813968406467002022437769240671411314083936550724890053287042031667439968219598823080455608640342220032390767359527880682250750135431613761060806135462857263561575074967039968068945479485721017221248142421895249903095490541358588179299603652013128656536016485177282312562940447010646261184582708169961395471253124307949456063157528747310026843143518242138576750441489303980298339186404319655279484762518921400732380969745427760100399985085862091818551609139870779936077071830513668468655899544083232416926856310207182837984347856226033282825515673048250827925060769453183344443680084837540607559682143211899184968679654878651095799505295373736646108046988043974437711212607280845767709124615579337822956468015232902146159020543941645781831773332733212395226321719020418131526129798147599767055686356131937762058359356185032197918831025814058274517367583819285676615933385242260757144249345907145887616000504916008108861504396347224948362030628859927985024940556790524592213114583888775453448026319313116583906907584739988879559193360741674443330248518880688923186012215834291290590926516899823379366670044710775606825230537392249553187593876169156198257300322565646494064404216728640490775779529144523296604435306045705097038295807767323074395632636074129303931143315186732071360717751319101351989643635001751486797471531100180680349689188100033294216599602054697368210703145803153182944621792508629249966312191624570559101415466894137)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [20027446818140112539342505393894271452183963896,122767925149711262755549279843177979430289488880986645710049760978430118241198952479293995118214883577,2444809845938492073119463148127756386150654,1486422505625510940827396693403717146355970,1005714842826434664493459700475314007492931495725282270800851431185219355634088096434501789617274952460562,1005714842826434664493459848707282180831637230456306477564848136116973273976957202057760998114507815496113,36997412994932236667391085199469004,67492380610020579671259367170677167025177909214721517692573714698662815657978102803138763462218549803600316574184,552897581957288587299858262908070720264867614890205982345567942499340455860513261902731109986647466238580584871995890,516028568394241183679761584575210460764315740215953019608391723162721669012133194855911870993923487985581063038685423276778559705385412050386487939325535125550875650559]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 10237467521450402057898482067850071007694665253858637273048070047050383870254982680559126257593032210190125283697865212490561201384038779471831953687699303405225763128808603356540312581454309257430855056460553616084715192505609080427299948528297199208987982556995948345007345693925626138339236639335938226425525551949076416152107788992813406358028655977841647530712804644764074960324373642651910953224206462979193273575537319824194334250283933217517831925847028142629757991290875976571711191809025117160316654467252331792409144204942771695266437218943976263105608728760873291157797162172521648045172638884741962183134098897195117648525874657691235338270864733521025846201462317060893151728457809046028610204157402460370271804275626977522142450595034288834033533144560090355807840367073040961703577571840734848483789191380106870207821533357138536324415916056662198508325101513668598472103203850254492000186485368673911293236503912812180836747417034148092284557821525803173037403942123521149163259463133324596497336107086457342827905879249038038825475965925041864576864731417296564319438479449404797592603905349472362403818642491730147160205304770024123861005312375726390565019120412374855458564910266325812332244672980909257346461519087852130980820935911281913236621045071606411311618907281847802682833612494064774487945939832980834272837562087573433267276828720003941638545893481963012560479823569574271124646941351203112596136726347277853396222758823744033244562818449384341506806669520956424589043613045523034419865657367929646240507319757358802481690665394196634482707277045619461860219483443475332627131524648334645757813506669119839411813723072381728817395065820519913268926556748067726626508651642639305324580718669902654890667327068096939451381079813682311277332921106870716033561113903268492698325116924201528353533269464657410987123860824321313535485493188821846347691165932044174802832162736334975722328172515549140210205749868482259526151557313071686902758541584942284283622946439697074310991842877759884311139460978029803784475269298936496071589773552678464425671742681026042987725428800584273245958690335017452874145605884962397630129945197800498252199940318548625070241524678666818159553729920508572351568751173905176648047140427116835096126778550201919997242452555172992123464197467549390799163417915824397733196727907485941372688490250357548998312802868773713689884095661046729747520371730223907269722186468664724929683830337781629389938733764793580845518146669350958612760280201204180489138016497005569221319532337311767822317104028306156797377073110479182968145160795608649208856263846400562243917213584153314291636014978197328993443833944584221019356494232485163169996244015727352286476901764713316451015639290784127457849188929920130532858853253559355144)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2867130022679353235913904770962750929901719646939803300766073575835126607177434848966751573749004283264783373522488815258374330493812,2562385147830997682055869534232898451026673516031323778683719128085687823074772670331109327267210697981458365743158635430,14986318988001863129339511699606686942174009873167315150152558713187270260473961728184107590069180,552916520696427225416874988584932091886084291420539098964335767960068947304454566764849793350557467239815711046085578,7118164818770290185135841922813661650793258302004129944924519126903796,494839134546827538015070364946412410280137370203210310515758201854389649068597055862410810898915424310301908933599565654198064187971565388157336587059779478270697909247]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 67216041352704984155351927089371499402394735888789687448808273410164112201603533144613662510443627122149619839244243083695227554746028358958339579095134185818820613981347110139313698269718369118426293753897470279794271899391523591045116712946009616576302255591352078558794227942414954513741279094226645024852548338080654742885372681546541749100136042829427095736536787034094752103256109939524443714841410561344348308799094107482208187967494456923290481149645036043614399744859389208093525581499654496398807408314952301423414284532281544263575989699722449657100050235760267884820044836129993239342331036605029419960882292757664347303815839756481739436627164103381283755234894348554445091916608059418051793626192461219833308027265579391666817766790515399082287644110874610974787619940446381427077051285637516787030485073938842931390992380626668868099961193100978825756204086872998200476378392844478459073371995253593523211713132914843462425508008794803166274618803875578184995918519557376791152567358021824721709654272230194876608183547076541552830660520707403296642535698380105988964788701646906331559860279447399224560821749173691237504259742764274371280642480148027731373467178924259724106394600363948424891303547135508722845436894551648198723656223631475373334963066274987179745730497040765473110663318439629659905721155064324385209119868311998975779176174057828666674878462152860255915075255404159552176174023698176478620673714531264301959099662783589340417718224615585455394640804701615312273514041716976248369537922300046099989099048825315416235320364548740480045066771383480914664084854120981285207480159238571934752605006896891665628395136558602897838833549129078013077002045422206814957007662320454165792868268947579265538797532871904475045747490581543396247334610372127427163428772810580282955495079256112317186196779421722187110326868143662741504344520142105244741397975604112744106443135896615931012084669781296543142011942214305819612065625775815749153949327280698576273641767828676768118477368996624582785027596408963137825092415167815143324630343522055465420547763852359624300226770870898007732874092079600178334148224903850775361465337689279121944299463904106448752268904223106897896887747192923998854849102376546798956083640221717804474067711101643421592078408000585549095360218184811492684877299937011175953069259457167915056117301442380547299293550448203819111836811314444685697033028345048798748909511249117419805432624285004492967634203554772928804322171552729799442453326899419441573173314394288344440250741752870012194572419253128148031000679744163942889496694802465428175050457194683570232018032210462332785039521639816789842876639054311576854852772847092289931857719419441591290708533540960773224037748334861)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [14986318988001863129339513135169927074611277659596534503773852823017936471914365201989146140323020,5871925420732398971548053488077617443693870578533218228570654542161592018689104534879316223760072696450362573,4660951431707867745091552086219778086209177701732776365482912408121026310771737649472888914748396674018815182,25962752094399687247799226938993907,122767925149711262755549261749228405454694116821212833348927563377478646989888927907229807351942982977,122767925149711262755549261749228405454696728193626445098932370552044106530841336757237193358060924307,552897581957288587299858156961807026764477604690562696298357464788392875004682499930811932605177193249323960238190079]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 4138704806601206185659036526052002582423130728849410554191442299092813854586747548993865083374186963252195836365465059451410652499155089174498205792925905175586372760752656213578230254710042083564635538456704153999092727667537528376675453960126276773608265800599457411904424768430119166730852549959929713445198004229323280206617149431193662652516566257984421598451927144711843634903980266516394155310612454449312396409573743102816304067017966943693426500463077843688242603926823894278387015389690346094057350932642185915784875822036922002178573724149531269781451513681319384940609110713723455888446740969496627107818428564952857867109007270106571753740600474821597440505636370449385651878932333274148678168810220175025169173485911050345819330608394055921353906674908804483231070316062589015786394012496944751128077505835764974512149738099114373881334679082443322078586319899692469885130668963699300586501540995146418014732720093768575523133616610931443694376677657691183997077944523233495021237510876622366992331653863078363419663055109963016346242064674398837704243640969749437139932618247854418581463000267708625534569380309874591482555312074862348078173368839789971238667110722096652113907774235265645803847326051895275576370926597136216485380495096779478239310055239593237967878137539197525924556291163844306998898017111848430560769203097694028019570223695355513342309341959155856729633682029118348532043958019633483487705367680863849297978885020042443102384948339063265202761148268963916790025322689901473493908424196837607019199146010776979547622968318624979009561241481948455457508787215600111047574212317579177421523604035511539828107123854578407047232172925147023996109963742530359027564112081836099417935129726619352369831140863231690236302640650486615359705571897950408452156924705420262138492091718443491736463801879898014652738911525759728991702837703448193910001760365222263619154599165416880523170824803471047834952558050819480965110045884910578831247693919434381855736978541201106057750459730365241750010863331002317443030009953602513816170447625144987049471971756377621219629219645298461290951244188004168329565012660768995262140381022259396355931645540714419877233278774054696922862759658105348498082139195539708359628986755539842273393854739785329812381232464110174508659143278619455958239038164334200516850681334319755292842544971082096986331517255007443929783357874422683884134919173735522112174156823515117552169167825560223320689003296191565812410446022570377985586667982823242753578240148658042692915341233493635315783347299437501678535282535231316323321746837527495806086364886009307085847971385497515090027167276087147294058720848288646832645608284165488973538439808414142723385654235986700431871207448801457808887102219832561631924)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1829384642090071182780701842147535166959376883822870751454346826336927063461294404313936932371,38182514128550852567789994690312422082225583732594903985913352950254784844307063938271325612652333382158197566996,69453588600582905108025860391415021000076047006590239678113130324901934133697875358090107991827262997,343611360027686931152521571837562433047,40888090232358596698845169780994998750643526606264374884231521927191437183201013177910237832471249435607074713115,48253119771937337701506580932526359668492231462474256200176068631565823145703166155512649296658033946824221503006,2341268975356205881830385281380042883378728,1075146929833946595020740559418473338910906232521437046977581914101378745464226362469483829182344487611945,373700230167265465733711406509383421683425124839679249720944483586901325184455904476588623399735805279710456223248624726692703811,10128658852009971688946111901765480668562551595348567117438093505320057650097268032331513038690895525889289796,676038921926664721323530662307590535313145763251220249371732200145694350204814604696026403006987551515908744407002695,75759250501384472633430338871557758567472596795777904860865527237825983875808096463236452659253962373909222370888,10714344916160042964549466078533503858525806387563651656019925985707667052313642660093848690208338,10714344916160042964549466078533503858525806387563652012859077734862452481544239197455839238663774,568963797815901824351996104274875254664206262418551802427113331069447926485274856483946607180707761598048,87771913553183072329854511837064924184100958494932405946870895473680398692991418683250508636839063139,780531672905078686889645498923087486872861560614495636446484861352056077906592021326549174734162947736432666313611653630983292590205977405533800,719027515827675725542107147866196778973228521507754850425336299882259691253943418745584160898458541207188,30830500677841897302371705392901781,180784175838539060289296848475253911303,5890273409660319564012297622198519168303764778434901448842868008222432113802038884834786066246771680938667971,217312732224360907002901833811235638072376874613958567041678947931215139264647117037022687549245578592656943036933743560024502245,395289557171710671817840575455643803867090461203977934183798986533750078474411678020920415115748702008806244266127356,482222592958143138002995106492558977893781019279350737832637160328769665576959]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 18499325284447326471704812909998266667552687767055500610519679088294828316701429239686713148855549865704836812837148325141941053743201924354214848482875116072319515734822813408495982059774386709428975698271064952327467874244853738552390101119242637120317874014733823495110170101101865720757307952672045420513859212089519811332685359446773007343112601480715495488995778787997234304213325281940283851897194015976590883964618149177786053927476940252719087400402223727726712707732011684538575625962024180267197496461983079043659499497433964792132557546755321026376234387500129336107217698220963188995885090639372826132125521359706123406482095869480775396550718082332426783985351275175013339297773895426640577506673113620570965874076729688387348089598019868420375373796066349932433165575451025605874950800965922649415252513183496592356042824751490833849444277044171716701760457985228783936761419990508961984761596441925718902687002445873870420659588709608368740948691175100798151812089315196626174563992963937114006135163081735459438516166767021525438751244529572098328351876149366216120544850097880810791066445819891663029799929990614432156200343316299054894717833017590290423848795175231386721390129502503760348693397811399857096717034879864918042168774938319088757744826695794243027684583948842131234882556167089188969613744551533969403525174673354507527707503832298679847740042827304507722928188372901982182655654212572020749194952174129419484962154043820521066956617233411248994332619360120924813286141717073779397194956195519385457539502120477868428155757040939691679718089464660978213667160543571592075764433595510124300931515237012220550095164184237050095846070343034765317453627569538944943414406499775909331742676757030014027683289419799698178738493404921524744972493784213226655388701162600422417318310014796644321450001880645127727887329074345642095752336795031803480281980457448499002533265798196578768007037946030236396329759919113282144779722663280886975001185578169169235970331372208803487611243406402897479895985946713934223713352637180100995506001942514345797327545820144649545309747410909839811016759919663794284946354291340607894555832775191851635961164660078901019661553634330854161986669771692825049013951320041246239103524870042631646576110605786437573467701991537256238197622811168838563007012952561045335337486352110836583988389052462394144401373165859367300149449631862123958085339873982616128772565919707250579765149395309689117457641972512330996732756607172322885212630184332195242457120827963754111890694322692239808370989122950511032786653749795683810945885297206554762316405076531963761466322882878868145955938745454957822483484529950110147774123415047898597517974407892861699079716262721681980251394700185380043019922959605201793537688348652176180931074862476517435199534487504952636)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [36997412994932236667391087615389754,592299588153683067879168989698325097476085982933015566379627123383102696574004223553565955413080942236651178246123623,492563259969059541006055929785323342747142531300441618278585569704367356168015381753687932039811034924394612407775526,131516928048843310453039270657698890916106794544785683094630645803118458986686431600123844664188055947,1307903432148442744695979745914734357730200975044391071291494871302205450721880207530987205007,3307948675236133855555488002448,568964344695422245558267909211641633315089279596891278265376382590328663315349922300555550760919797707153,4697654129345482357603314404058532231796023890747980673786723558418829711582212610831824252129574268526768530,573444107586118451855873340340985549180534825590184120557763531153461992574985483362136343740081714082195,4697654129345482357603314404073357237721189029893304746461117132121168684306435404296501055932087396405981588,573444107586118451855873340334652175448895158311772191710256743301071137328891272480564563711160737706389,4697654129892361878024519461487891123807404113765488011615108075597599866899784064923959113936270811960816022,573444107586118451855873340332843034482503641407299494025589791173271033036234193393632921561424675844503,568964344695422245558267909211641633315089279596891278265376382590328663315349922300555550760919797707160,4697654129345482357603314404058531327059898782666554906539447084248117200671239666960191508984598819124654489,4697654129892361878024519461487884791427523948036050785076865412977639141197497662705613206099645379211538842,4697654129345482357603314404073357237389729957365895645493455606026079550283156030469322267973809511577268635,69453588600573953168116507321299283362394115229213091192581326540314014112991376128283283893254205852,4697654129345482357603314404051113396122102082918472309943622582852610365494535438053961154433414387009171869,4697654129345482357603314404051121538084835654240872130746167532316220432563611614733298966753067828229812638,38483182627598191473486351598047429343914314350659189602033714073875465307147799720033182249635542238895326474655,25078936341750862578799162359292954813520191297184440591284020248012097951475222833706458164015373435570475659042651839096680796238492064,4697654129345482357603314404028882219614234543221535315518784667561881369144683636851337979254880086513529249,4660951431707867745091552086219778086209177701732776365482912408121026316753263630505010342815528445280367010,26692908922110069214875888005722532,397742645635668722782941608,568964344695422245558267909217069056039015948848270200526132533181816670567177996561117166733405896946100,72151889094243864628509955380873435794058446248847154303944701106229070055701524628619534447198761486767152542175,736945473765098159226566626807100694118334033244884660465538280223128205842326322430063128176678452441599]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 36231503001756343513932095293409532422798333280038123916745082597473170097099648137225741375460484328443063552102149514504909201184161892927176582558689492108159620803525694498147396105811777041027767652496241995199983269504428067184860194727920052620051781358901116545567225714709818942045747523445338826994978520401750494030114182858985304970633787857994923995751128922608253762809482095527842563018939420895110960987930345623233915957629566789501681741686174261498751117022954077243675482480469815036799531959839061895709184555277048170100698388473501611184515572045566674067216687944355665684586414734584966957720918424823858986047662091522155646645991719375068623017288678433988861054089591345242983603143754169961298783003334088267607169339857649826769657929539785501110628956755280051775079394492091810764976088017073505236792889441811976073894243855806098969256741196526582973569085949669400869567064931669457518530652092437217378246409788703980337923836336203941313958113598797321968487556591086490338762123038945995679780388176360513584816557088125393270821607409646216439318446681397995866018417210400004326746349164321245895159418280085062279041083720997935207944772598335897486795892198677499792297135129240420693007567758164473888327890599876297449419639598164168587282034614527346233341523565084142403333098697854373201489522825069539837608408553493730332059254562607256178157159795529937502252665315363052708141700386596466587609355167511780645768383348580348993109696506145682024263035479775464149368718510725303612246525856822576818841279419254279775754187052940449570931312229797468902890009094333341782898783744756714107701815583273832190548880980873119406231262164229487023663101227190541235251310797372005899932575913973865984151105174930053805987185847070473302477735319933327454092725597175018325727838675852501389696924267398422432627447028358362127828786916098916877603311898069661583295142574293812584897041205319926896274841650739616495069369646508777874168399427420528743413805281782756928754193512599123562913535790659020938861995451697592893402658900586417956384192812345715749154870300068475783449690731234952034912962968821432365145185136811670877932943720373472466075076940271676604537839089860718492567048300028265802551525615849693523053696779329152019743929603413973013081313485300690898219735786949660136386307334732276472476721601479801129000885119432085746661858704837248133801696650049113628235574676804367543453903072216133659943771160891832259110806536931670532128471773457101374769298397436271777997197818763516025647733089323459177375347570652999579789011016373011518093451261610598846783149535313599662631389553360640458338480429900352299619543074238126754789174175851970888080484844520289157310994853204471005916249173879099661085562544981871777535527352959070689526901758661903160471622515611004493034029592)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [23853213104340875800282304516043289,43567457720965612307584063237174027,4660951431707867745091552086219778086209177701732776365467938592560463881425659378453134369926826596891734802,402582038136814802204472088,9048176972784568508932513382222624172086882228157739545376,69453588600573953168086864546123071343838271612792230690577453263063483434187602740512130736769315617,8807603649199690506409907209191076743868982418558165186775113365543739536001044525303086967758982382782362402,1547566552886789984122624870470093267973629355485377317,190383647820963772916143141778747485720275878785831,1034939119228332536935333526844033721616517618565106754295421474554215331233712917473164112771,7339764534966044738978980985983641341220151364355520485542028135350160240425646417295274472262469067709985669,2562385147831052732756653634395607681888564024451416715218209588476798738661959677925977090329571275713940123076461179782,38944762041267400769707977877271431,60127351070441838501715811739854768290636946441230109112181448912728284087805029216338239158240897738707279393672,9761699073451560255240005726509956895284844800163024994154923738274751538879979765030475091965420539681551241,69453588600573953168116507320967824289866706128245429666486237406290734739164197340325006008425493386,568963797815901824353210450208164862869442113283342764718070356297554728423442565400401489883211407405963,4660951431707867745091552086219778086209191188290136965254573538776953876650388936273381794840793834567349132,8578357880239132882154444372363951743923101865207364707524349646892276243114650808781237158785933,69453588600582906079375138747210298931214538464210649616013129653069959155604009497443764216881329038,69453588600573953168324041120657587240311261362726197980083594131185412921382861086530589175482266511,568963797815901824354910544896613418189936103990445751076369901970326856481813075186566916735463747335056,69453588600573953168323999506439913899751093023157339262990457538728832584877085192128809637735674769,568963797815901824354910500396264687570175697831327828803778438858682318826701879698309830167655146959762,568963797815975163618301718201850385006854523338854524838210746422348128631371396862276763599899184968595,69453588600573953168086869973877254343034932092682152972823133885094014636089042090086381107697267604,69453588600573953168086857307681890331523619645859546427706960610133600709724276060080603548233085845,568963797815975158644947907626496988323824498211404745425707700620996624936258854544067209929000633873302,38182514128550852567789994690312422082225694214472802019365466429660806157522645433269214248639068469569842688919,69453588600582905229457498398453830403949954228921127959960137567758918607936080236673139439602611096,69453588600578927007816637397640788143363887191610119306205041108295555130835761786741592648574940057,69453588600578926643566220105316587345964779662200324310753758786019394896120934960697039172598346650,75759250501384472633430338871557691871229196101649340883978162233591060392296929054271565931685573815946549769115,620620080775840645785035250080101234764578615872516161508081733156803549739826744993614309249866743867665814525162396,38182514128550852567789994690312422082225694214472802019365466429660806146630950424481512831769889863217390400413,38182514128550852567789994690312422082225694214472802019365466429660806146630285972752805561130524308817666225054,568963797815901824351996104274875254664207908726823360016427433932733627358530250347906654683251855176607,568963797815901824351996104274875254664206262820531527745637710078060547085003797331017919091467501024160,312791155741088584235335636503039361697591982158408144512567186774189714195644083568085521478615645710625583631807393,80569065710905282917265833944347637165181623335452737822098259550672231039632504346252065263220737752239618241442,79967838809715181610926126911569566886173448602932207935197193061959985529203164584725358319634236964263442887587,78915691732632504324831639604207943897909142821021280633120326706713555885951820002053621168357860585305136018340,9633263150956116250589799756373040026600237160769199271500298410897697289762815770151685264466528098280649637,9780047062379480827332892293672373590811217320075969263419504096618460353832478797868166451865576142220145574,9486479239532751673846707219073706462389257001462429279581092725176934225693152742435204077067480054341153703,9559871195244433962218253487723373244494747081115814275540695568037315757727984256293444670767004076310901672,72151925796941502243122447248986808300106373753167670066676038616270205866821556528230996055670764687124429124521,4660951431707867745091552086219778086209191188290136965254573538776953874656546962404258130328722216998515626,568963797815901824351996104274875254664206262820531527745637844007778247388421884476425202731586624271275,620620080775840645785035250080101052765354476677707283027703440086319636881383638187016726518102857033123747049092012,689573290951031941168946830540012291720226822656550198280900796805649459964037568147281908243821736279785542573470637,38182514128550852567789994690312422082225583732594903985986981591213529704893513242778809536345170129927700329390,9321347339181466561678373492335276340366824323183537634957388977658469236136223262951660021346867804400366511,9247955383469784257010539413009712726482494237460136630751155562102076765966471351406210005179274576571511728,4697654129345482357603314404073343666568641814437219215339414399066185360364615913835319156306026742436443057,257251089634792566357180686344936302922139640805242493166501276532344415510798601144517269350621734801300818856810303474307806130,1191613656427192413969727261536859972568950781269851442191113828498012186138741562768709546241315936777139,38182514128550852567789994690312422082225583732594903985986981591213529704893513242778809536345170129927700329396,75759250501384473100697874334213202846427284510151380493483328830427398036137101788631804314563223687087022781365,76360514105272211387537064121382383567106381931069472358166450523950861160953160696350551136402363971734798971830,8478221264718500142586918447297300646194092215175799229156536909981520752863085488992298574394295,625545331550389955686970664329497124259238326725333928805061344609304205032285148274478392801932078241162783575094200,568963797815901824353210450208164862869442113283342764718070356297554728423442565400401489883211407406009,9780047062379480827332892293672373590811217320075969263419504096618460353832478797868166451991685729221718970,1408686132440353328573666008879750566123312072952200622757073147466511598893211042894460938047478001823035837155161328868829805261755,4660951431707867745091552086219778086209191188290136965254573538776953876650713454827040221477500599994004412,4660951431707867745091552086219778086209191188290136965254573538776953872662623819280219569447676864721171389,620620080775840645785502497244208023211648602349050521028273708206025552802437575636323836929288908500093207243240382,38182514128550852567789994690312422082225694214476095037275290755189205154747256783186333331721085442683681485759,9761699073451560255240005726509956895284844800163024994154923738274751538879979765030475091965420539681551296,9761699073451560255240005726509956895284844800163024994154923738274751538879979765030475091965420539681551297,568963797815901824351996104274875254664207908726823360016427433932733626790533648553315057878361616528322,69453588600573953167968274447616608235376741066959415008012415781013250307250645998060540668040819651,620620080775840645785502517615563890253337111464211785083570302223178774132404510530384086580085255848393685069837252,38182514128550852567789994690312422082225694214472802019365466429660806108514008417353265261118224409757061592005,69453588600573953167968274447616608235376741017889624319492855557209799540673217781089189550132147142,568963797815901824351996104274875254664206262418551802425285472724663342613452169349832546181578374624199,4660951431707867745091552086219778086209177701732776365467941516188251976892431424034459574616252351160366024,4697654129345482357603314404021468810590324158887459414055522216347920407234408941145642158670481660357751753,25077355767040583982591027919757776502488445755570469806292749211627781850600910925256354898835114979892100600981232910976028980019311562,373681720600136875846848307844367273209327622132756652358182451194707483326793026018540471511913950981846666614037123111265088459,4660951431707867745091552086219778086209191188290136965254573538776953875320349634195961771397071331829855180,69453588600573953167968274447616608235376741017889624319492899121329593659671647534383381020827300813,4660951431707867745091552086219778086209177701732776365467938592560425764483489981020376421175024006146929614,568963797815901824351996104274875254664206262820531527745637710078060546598126930430718720940167074526159,568963797815901824351996104274875254664206262418551802425285472724662677269277622803090141865533614699472,4660951431707867745091552086219778086209177705025794275292264120959471997732018083273634321122406063182820305,620620080775840645785402372851899230558948838669156392845563742768736871555015794423068567111981342875567444835021778,4660951431707867745091552086219778086209191188290136965254573538776953871997279644733672827043360819961246675,69453588600573953167968274447616608235376741017889624319492855557209637212070536851466948003305206740,568963797815901824351996104274875254664207908726823360016427433932733626952792925382528421269939626816469,9761699073451560255240005726509956895284844800163024994154923738274751538879979765030475091965420539681551318,69453588600573953167968274447616608235376741017889624319492855557210205208672331443063752893543855063,4660951431707867745091552086219778086209177701732776365467938958471014868354611640926666290323189057749890008,2562385147830997682055869534232898451026673517841679519846950394054162138691563858911946391386906031923217782264385614809,38182514128550852567789994690312422082225583732594903985986978590018891611605238302897008883735358011888074077146,4660951431707867745091552086219778086209177701732776365476926097414415479932280066271607529752862314389943259,76360514105272211387537064121382331692250403613413922598365166631768142896000030489377861459404728426652720280540,2562385147830997682055869534232898451026673516031323778683719730491238117724844881455063337947170230316880386211251860445,2562385147830997682055869534232898451026673516031323778683718726179537254461488709560165875726259075866847529458991215582,4660951431707867745091552086219778086209191188290136965254575366635298665221863616676848920931518358206133215,568963797815901824351996104274875254664206262418551802427113331069455901853249565979184030023071859586016,2562385147830997682055869534232898451026673516031323778688658253375252359925658914691842111256491079306180376948082062305,1075146929833946595020740559417568713213739699744690398657201539821275073709026045562925566807282666288098,20991059131031533011401683224435904110810509458159038626586217628091696240154348196575286001277496276266555646873299576796131,9780047062379480827332892293672373590811217320075969263419504096618460353832478797868167485027368255466091492,4660951431707867745091552086219778086209177701732776365467942247206690476422645975321519589863246526129746917,568963797815901824351996104274875254664206262820531527745637710078060545786820637926568181024724617376742,76360514105272211387569656697003735337249450628868662896728889543018929035319486466450576532362713157764001149927,175401428183083481921464366653289968014589962925032,4660951431707867745091552086219778086209177701732776365482912408120982747981820444507520498321085988778128361,2562385147830997682055869534232898451026673517841679519846950795764117356921396317557011741259262187716433658811001189356,4660951431707867745091552086219778086209177701732776365482912408121026316752533453850921094231349948340876269,4660951431707867745091552086219778086209177701732776365482912408567073895807928811629175349924191085038515182,4660951431707867745091552086219778086209177701732776365476926097414415479932280066271607529752862314389943279,75759250501384473100697874334212965701514649395083554689866086076450991698897491291155700785756388355812056216560,568963797815901824351996104274875254664206262418551802425285472724666001150662510488529860425855143097329,620620080775840645784935125687792442230450856197330983971885203016731666508433531749730177325870302529618158689563634,656327848222824095232090551662707379862941632807422690966999675391367685595293679416217118777656556262428916316222451,75759250501384473033948279461684651610272562671638737507256555846010085556003100774045643098079296527203181900788,2562385147830997682055869534232898451026673516031323778691949664224405840411693283407912424476017174289907409501426922485,224758866656814267221496145124509540772493893767458916596390067849477279731311361181820114401635513936361215805819715421730878454,4660951431707867745091552086219778086209191188290538944979893891014307269867095341197639811971460156268590071,591068576128544786375659087866684358732058804758801539144574053396008349538928027472297031967919652416574449114002424,72151889094243864628509956873268103843592750976222415623418258307835520037571465993954668928372730617393305465849,656327848222824095232090551662707379862941632807422690966999798032915129901167867049517890702227552750472898396926970,568963797815901824351996104274875254664206262418551802427113331069455902583426220068727798150938870526971,373700230167263002807307021021017340064072009782899405700855077407184748903441729922102400749907941336367748847856298067675427836,38182514128550852567789994690312422082225694214476095037275290755189205154751244629442873266636793136604344595453,568963797815901824353210494669611817276716620579473924832456001767310135399026907921159536489336372573182,100895417901881143511824239478052191801162422512280708984669857313379116997895168674994660186133738495]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 2160133923586533728247125415175356011350916549438885704454702947463712739199292839646839443224672231896342258742913134245968297619948418093632218078687077253015516899326068233503255860103155138999778852866527692516181853035075622463931076186164297117696206010198201141650742315198615683461325649283974000879712994544638887590042375477932250845836445148655514705574887763328754456452943772958288230390826747643855926858959464694724978696104639646178049853335214215318795178122141106780815147748962669050730503116633440419136917448497695895526924727352982342424622418860788375622099829622970532593731792931047801919490516807096177974309844966726218533315190704547437006022130735472892830043634064690095218801240723363506462297744826960691677209639486718232352037859214952089004374123899041336637047931882638631708287479051900170372950078143485845188435672645405249484424749146667643128991706242482340108288159000637965606300961082012337466912982759423718144016752096785863003324111156306072326028187776172064885104409642631381305474387450944546119689462012552130635931726436939591351323945935916178006061901415689612376721219362347035095613998795294955268685961235038173916437527238857716367045672349304107489032720000149564813572254803885792273822344027413914070949775775760654879268254079662000893914184634340311499124888901314235922821806564444399163935768179055395947524827085468471788325075920009500729235483871706874339503491205322158727360093535009135955973730026033153044716304396321000596182701323396429801652932836647950261607925414786704210568203612464929392672694087034618807004090208178338416505360843410296686292364267237729834951563327693586851787974635982422356713915752927118169033807399642287135544497195028393102257068315306053458483451275585938663430147955698317064189329428962589221994520040787931276111163470014329576613122466154950335987801937837896897858669834703536098728962320787998231685723008853735450926813422627951184044627328474209832071503321281177918635337096968277464437309171051499774712522624203143821196005719924310296341818370200638415196081750306337547609570105988217771718219236649853116255708578107148964036176223872809275433048878986929603384568086953615577850018207300844150841815805653421133025297447817527167676169914696655710991584229560310258215053247084664779542624214355774445973896117775512570578561312322467510742717892912618383151478568763344678229853482529995687667757003938131440696291831575427730479143088958638163217031276863716938024450933719607932758768119773623563867959592541821752631097842801910663898726070339383738235357034314087543608794432765049732061241998675120760738565907791891370261615769950940312250876274072506161717463687164711362430007430286073607170195825241115764675719131393375182462626728855689179986376458419321088130942598895413625489607017147161804899997743709214549940147989293798738461745072104616604066437466442153927502014893381520529537787902380825104298597599973305045704000822322990876025083141190117667370700348111958721821348518540438424619961070138831412571892507197608402331970652804904151224960231045979032847625668253914205982495399260201429043060194408784068956525352444422735572050719032225814056733821779731527641227093355899122347890672514521280160179771570811715716643252437474505639260487706119109298303052093936946174169773977288041128826952635556442017827460331308058984)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [91052789640357589852147979456022895657073160073261253020753889584532137991352424556324071638822925312,568963797815901824353210442794755838959061070819672640940273283502357005192054218244161900944254293881857,35534320707623693191347512973112582032000985662361489917540087792745496836453843457693942080161346112966613589839680083440648,72302195819541389888276022075040196798783940353868002830523744585861434521273167547856585610378100527205466616844,270789515875616859317126702583660113988606306001757907246268644889135150627099755290180285700220910473503615610808957548997227534,4660951431707867745091552086219778086209177701732776365482912408120982753963427594803019745928121291848659989,60277657795739363828300726064786139230386960019768897831217028629254292262005579845258512860947364463837901337645,4337688096331189556072227534416101206911559100559664816153282922180762397502982651656848456906364076516949099354725135413,1200389766224570503914327116355751613852299509790848062,13384328711061180567543245419979522856221981481399825572692277507320605466138481315666886024869120,109644487562831275577833791156428975994111362389468803571990911337607707446287157060874244595699004794,410065309495358600155346551036809793581193262367013649292322841614831924523436113094877974491665428947712972924499329,898207642114713809533614417178797126468103250881428337953619901772408704386715192100527490756394856068504,7358117004203735527699369305676945265205617869220417838287550892685056915030430252090388239894153710570419698,271466602481913476482287159229723244512737141038899072308659850125254372700178337254556208125383657249447966550033139569975735807]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 4880108161042630797954999949132190552586901112097433030243294738753807815743328770572826187244192387016312648220443564330550595522550613503008763657698803740419571510006342826351943176204303004165841785282916107095217140704696924897493958317947071337359818940267486423870953538436065090923140940272150508585774921222103825572816406523805604635250963951745682402711264591036917479436455395001100966987591000411220945680032094534287319313293700151502273613236353622739017785737281157739149917097692588099392674156689834269563476351967355075087146704344960695727472828316935398879820179636905964228185020751292901234836715306245520643201847362005247231307209425153052334265092206575971701669969994729775507957926480608106179018937107582217360903047750865847613446979863072175521898996251927580002681338150180371976290539674255519024250824666311321443709890259546798286389834410361005999115621389346724804278674192269740497054310064537148176924821073755051188418933234637901694710434950487091730014272952874064111212200893245701396542586921977037989637905491997906058923532634168234991125682303260355572594442290315919367036990296751672099876578441750649928022020342174933567008893771887700800291401367480598671394046089695996862065541835369688854566742965475295114731436052270467202795976395929738341913614734836598771014131890806919130007366171093736795491168719976069783554480077291282026505764770566452498074799943739266824021162655388943525294226341738030234079069427453178936675004649119688289440949546869341754681480744128339277269043572451304381607358636652598180737511324896667433694198943457899490523138626974484873404042387677381274554435718530330559550322585188266936897983477602957151591947485537620920621802729764142247957936027831556745385347011649579141831229004216948485593283708230595245998533316931339653484175744212252329078810485505323476867293379460803781587226235902137547153031750178677573078982825884609688103104986109827867018720610198210317220775218355096951298374658313128417104252444967139657794763442782893595489263174030681903854717454252399178493202381215580607291892927219332050017800111048545016881211358338691032023528509491467322959603344105791796200662511100855302550891874623950218397176690283003060239162464875311812307901851469049006649307058229232153374297107683391211592910386021342655613806999108940359594303702925812252174731631459770795526717668423769694017245072446511883102306432997566924864917423032160069947973387943246985235816713906906666083209444270800972183230315502807148974083989700069279373106490813307793684260334846350081065434855224732107639989122702292472963521846800795666202331875337497005972460103592693788047932418571529157056926432925144753494324730332835987400848932358688369659129773717685944429486347092442724612426608910951659150499115308079365308670672293078028611881452792368226)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [2009098880077761702631933017050561378367179,285799435537612702230394084892914169705,1633829188361960518498931056060234863498435918030940871393277343198906458684014080520330786705,826535263452210327648864169804203555235122565220603568002415471111201727258063514289706832189047489804178,2965865385521175172017205009733711988787219088434248795474851279103921751630744475398325038513356006040255440684094437268,4660951431707867745091552086219778086209177701732776365482912408120982754628609510072736389435253829677463447,74648409204485000419354212752640735416924389341562159747560626385301524841684555409553485029710083995,330042799737249488999397298,69453588600573953168116509130440249753911019701910775859533454340418306770070463059925433629316069299,611519768203141123435349710869632904535444597486077212652016517462236508803250841444380305128389467027411,330040438427905065587161044,620619780107341599813061336034309674231667486309372494626930498914300559535973643805532929876210359241508454614022101,4842033775645038889989399247807952338260483905235394222397149676354916931894394097121942477871340965938816089094629734359,611520588522295468458752351803483693419895438795539098762571733631938818984600273702595787238472029419498,184820674540638012120369971547841147697850877440802583661887959139804438009980152089917463974422288405947640325226624150482827263]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 987018139212294930374769807241893845333525683550687091027849540363012670886814329653857902378593607143330814918373565879421522375190290559962654430884455972360307295523365135996012390194850769964055113118083139385540193577781446273106640433027735613135219104080999510458800996106146966367178214019878791558619397261400427901791753434373295794891929566171157721295751084792715660536606568671568042648588745154750714184717870461380010744721663563118512142766496788334248447805402420204751248477736486673926066885022628750016220827113249508823184908239754357595976914653720605357068520726429277430307941074733993176603349845832334210828873012421159263032187414108942556653892093119157622720559852302305507527238967064635958395296233681655464596877598952210623986038330621886920127803219820487696706285704728504656826230759217402083212733677881743967225042843804878246046898594197484459329500692345820773190324078616750442423529191878090335189623805026306231410941733505486887497362462871074706052706697284347889878621220929781826197166912991155362689605958886202743633746463829084418248229736729106966986204493412632449030812101073893092499020665766816118830585709046061506211282099562949028587072791028165192297041758234155711594905197204027321881367876857388064194488221902424521850832279838491230830999498257334798842203646680949754727644887007852399249180127779198738384820572078347757128469911541541122767565675923955381068242426306207503354842441908759794501385730696391175043461805490782127337677012966072102296305546813357124451822990536111121633828443030959474110213212896542920080810956878618329835654657835044808463863497139552960178263898239025084508321614191374658479728477059582902252719499920776034679418386387223423224502298791586347826870753960014289414229496665437395991273349274174170458128470337879238577999343685168953777916972596584177337929013386806287972256476255807044614791073310830516666026775569803593698715655193242217164105394934788888048391583776001532586536643003646155109137294757013432260831885403241496489368908859353649002743757695764689682421652017565875925555180910575737736619134082764420023729158665873110548242985915442429027826027889962592176615075802077969753392230267243410211746094238590089211589259546449916218736864096436817544724333277215983496834723788325860546042633107491935891246450174876664754594231708636056170685150620982789706951118890810565462502883990446503921201038728870969566517371613652604732376875555653807417872712434348216292557741601285151512976690184671024661008333351839960065812133416023691857009025650458271922526523198848666263714012230013560722018980573427766086140466127954651108516120445687396324099604758383985113939687450110029538073265751976731160059428679621155333908315206838948696011001557945599139222564470362489588176285970728100)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [568963797815901824351996104274875254664206262418551802427113331069455902421166943239514434759360591804679,26936109636613862862281541545408776,568963797815901824351996104274875254664206262418551802425285472724661348041281837886479332251334502103307,30411136949499266549470160039041700730557642097287280729196261106080466821484802891775647519622015476207217626539049927948558,69453588600573953168212839100772063387257065744487714971869523184885223663449274923232248021582461341,38182514128550852567789994690312422093986159561462374064133691463983722465742482148956084336828944193166533310878,4660951431707867745108959370961966458006724754018150117299790492310788575624008720620500697780491588928125343,568963797815901824354120994719288851335360451306151865377935084053460938270215738230597162149520166992288,4660951431707867745108959370961966458006724757309962700964332071758497921784880311887233530544542712042994081,38182514128550852567932595166920429223991089252326427264166413535537946383238641588155550440641602156575227754914,38182514128550852567789994690312422093986159561462374064133691463983722465742482148956078290871608489119534135715,312791155741088584235335636503039361697591981937417453452602260964191023246272939100262894109472118579426314007198116,568963797815901824354060301149554905921696276727758306221990634184037544533996253552012592801518580775333,4660951431707867745108463565450461870824025832949233311652057822975616899490894064221983597841022509895498150,568963797815901824351996104274875254839452498576974482299889496922250426632952413989312494707878423280039,38182514128550852567932594669597192814204447096940887304737388964848493654811029723665901867711441266963799718312,69453588600573953167968274447616608256769103830197080358873229602770540759966240010999302030144682409,38182514128550852567789994690312422093986159561462374064133691463618347056409756419405163128649873438252550175146,2562385147830997682055869534232898451026673516031323778683717721867779521977216159502840540540104458890509206488562645419,69453588600573953167968274447616608256769103830197080358873229616065335746514608892897031510934272428,5538028350021806774994781882381256278089266531089723672905517402952432424540605740536366023488857751655653439131825060269,69453588600573953167968274447616608256769103830197080358873229602772082233004474883678611440069097902,38182514128550852567789994690312422093986159561462374064133691463983722465742482148956078291904698219240427207087,4660951431707867745091552086219778086209177701732776365467938592560387650864147015760311144030704027887057328,4660951431707867745091552086219778087644794868342574959000694758742474005909394094165668589195853227150653873,38182514128550852567928533528170183645790419623534929231902151295834024300249111009603853749589414311762528942514,4660951431707867745108462047740389819473189177120422074800041503733044871053063667544799590818941089744009651,568963797815901824354121016963130671143399017020889581743849312007036942495031471215102310066870735190452,20991059131033186422192413437096074891747859588319827276498344738538536706628040182785104113529799930255165359389987573971381,11539956796951374467730888231523512228652547135021720052441760527765142223848403349711471061824947963285241912940034538370456587566430661,568963797815901824354120994719288851335350577274373568788922424973153118858297346376292182309867391924678,69453588600573953168212839100772063387259877984156859095658773104047368581761541063513372369965136365,568963797815901824353999726139159653276487170492510431911868176672127691812104233471091826225956444551664,1408686132440353328578626369349624509065014022595285990197300766050668170479940004821678217974808329060252117876879967802499428104703]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 46207369409369980503610037431276747451635957317324120319039763598606656453470505409259077998547469664697317280670571411073814750287919052987920775858412515691032491248374203179663466471643361868412042866376626327448357799870358576539778607205579335502595482826846736100109693640648523418480853304219438317792131889337958551275993833728386031740074868777406038719162694560304747752348561988225843134903920485970293979470134053585582426997602764874253267238869772600464415028776961477670335870055788302826373558134451384091780153897775542525578090885413911963350699027555801338122309831177363025857919418560498340781442405376049447769722059265228009717978209811789403038586778924639260329865577112464686790185510775103461577810986591162510538150337266650395326742975398683930914309956575072800515805010037374511868655555302626368270628675526400618455238358951951703490231254593151451525650059538747665011482778703950128621965315915261227304987683346349500920481541676894168780373203270881965685229742852756028804506059565071638067554277253717675581492224143960638999754627618372498774264368592106362996499237344911630064628060088616537799324915416142252661286440092558280191320699754021708942103464872177246750437490559328905757055182913410758127499829584849239973441273650817624825048433152001500051578072361055993576440887018040617467735090639599591590642194508027173944935123131390598863612834831945799065518709249723290547246120040675515031921755884958334182799772321217469860195633871371893510602687393920426984958107504187555428045665948320263961363561820952230439166767322419200358170767260959686006671544674533313844278533509816500215264978216830995947914388591053048987478465339141868440136611913254386707628179915720267656458825954831684202849623611809156013808820902261129986206535228888838475601230709709579747570774015975057891681777975513864641885386475285049454647733517917110942497117965808275284078789348173853168787682804206989705468944326099592889734473684361945787478428140503841217943935163673222366362707351765822319790156770676217870794308838988608814231301615357244254969872042032912699176780542362925755933255764101714224609778689407279883066838067484478698673899302587902323555948002956533854067386962490318968563174823866554298411040514106406476719231184431467891664834073472761804267955898883313806788430582170945747723265882492700720404529366442894584450424523423597561013108301478831433707235932506127856038257679445101405949332478639782654288047164821012701838535431810202271567399363456594436295418755666386878380665642485800616857493709984313118395373612024687426157409088417944711428033098342396901105714079999631974049439848697991167708067334411442620583151177205107297573910171683762177194009376779076209670961923960320532359377201835022984772453893496940763990608095406882430442377408596779236193210226907174091151806499507812411138650158088419636139409511518994813450497358269778384)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [8478221264718500142604106335543464768952278533262660519027041404404934506259909599058447250340383,3349168101799700665794256680112878168144777644047403051750423672557539810033052460224578193437069219733977513265188682277,38182514128550852567789994690312422082225583732594903985913385882272472319209878243940170230693021479228630219305,38182514128550852567789994690312422082225694214472802019365481403476500535315540127505006681461707552128701151789,4660951431707867745091552086219778087644794868342574959000694758787075494977146175400447956773069422673902128,1310985039853303936101066742157191694733625052415213966118761904300286521990188391423839758653706652992086478254285622776714023129510500546755122,312791155741095304291583695604932578355537600641042079494410350155859220983415310847254404724201012459135914639211061,10128658852009971688946113116148461997094889487763980623586403014909915200323742665680733717548952384635517494,95279745227670737567193920459325814596140676038871574006061100701508491804721932717550005981275982582728065443512129610191491966057756867129,138078680223192346104354605551079230949470347934145141946680062208068744495371017791221385756632267324,568963797815901824352117617424181068230979694134482863850203058007452922320393680851444261055258819672638,4660951431707867745091552086219778087644794868342574959000694758653113132767711121098141716947243002302151234,8807608129509460723037408111463374718566766215477346456955138871037887190113581330839157380483090500429134418,568963797815901824351996104274875254664206262418551802425285472724656695662127321259803606449060550130260,529502640778179365267567460607054259657074095229931582938897016671982330084861072612231593608663484075983029034662485,64636552829367598666394543382202328892051296830983246289994935992183368967039561819981597980747644505666135112304,171958756401410318429402588974578926475759693359755342421485587671481374358218242000082545394635947211178906637044597073968740980,10036473376512141937144082348579855832362433242,4660951431707867745108461987017153789310535913765144963852883909497394401360131323739410163607510856050522843,8807608129509460723037408111500467087463316203859314165173955987492323650781424716256677092073057691583494893,1677031148742571843706129690780564124744486,226112709280896696352149667675360655862062466558154934099474396619211130187508053459297257389674358090364978731672646101613263756,8478221264718500142598678581360465572291798643340378273346419373792553448804381927901291352275853,568963797815901824352117617424181068230964882182961814916447442920381267106033006497576280709695082183566,69453588600573953168116507321188855420845466208614135098784894133074796369436649943400683505673419684,69453588600573953168116500082526616312664654684960486632535602556978390988855752729212944229012192170,69453588600573953168109097531882333219892373988562218783438109738522034902823436479686425320687254444,36997413005813306931700097079229357,38182514128550852567789994690312422093986159561462374064133691463983722465742482148956080710051611463262715100080,24169095719319263934128835344944636921943042792895585371299049518174884315546639551504782354639721615624601344798062849731701293833108402,38182514128550852567871486076923340280549604314460472161168119561194699422396957942087024475819022592803988421625,119640824203949458461498441461427387386,20991059131033186422192413710702692795232341833110585733549007110270505941883926620349578107662933786616304542177331985366015]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 85229528360474197012610221611371971404514343337004507935228273343003329260096407849961581386643087174997623635230481458517756549372285897112656930790366811804997412510261385276236965892057883593308048504660361450623275223753263482661542109842335324346274097460948511590205546612528167580386294856468917758417207156940158008687286507681486556745605835814438627713290725955571895366109153029796170464001328159274034139568002991592859547463671316182837661951839336356845428678362675119517099182685370413450248707830210109033329155930405732243339373073997331076142117273699404347465683150863295596626117656109978891973590071976232785465135629215230177805387766819524988459155324887409816923359066319269608158776261821747966443657980882910588797351798088727050769069179582269550942513457797047001572637103880789804254145728634875523502828869726671302517053526497366035018930781465680965819504935214989381367746093247694922575896923646669163512083086745993931364989773382796619409963698513996807340899575029472813665128566586359784129222166232728312226509892285584998961867202957453128641026774716357976817995978304544724484973379664939540605770150475858036506502163808123073064115320980755776706558161754254710505011912540453069536955643856968419882379009918805217685598340562781010394168221199044460356641570396107083694007194391279068298400593488870970588444917136139469750429959915573864603041664831959510327096944310757227935969701064349018719235078784863970929200083212721597563484043196648959638744629475112640292432293352406708917299953083608522510258130571158152932013633529765350826668046375454528859207796361239609024681256783748391826520981826575891651571460267876447642614458252005536659550621804895134667256666367481242897229941625759601265010196597034508565073931669879670640713700358849585363716492559419404641323387117390522536937302612675580173807664611166401057475368538522523890183675139563490681908901538855932974866407245726321859314597587769604274870953277547631870760495633559741228908124357202159082672638924106136285624946390635948733374978286744201303230401012643951326939035225767393554321700478534926923591997133367087415919883834708970052619174976086153012479499664127728527382802931834242417114344346602744585316768716463351372421654764416666211489756388152284376809894357343035593845948558421236947138363793855800725872906390299375856258291575574907895166471211812864962410892695159535351664427623956767016119950747098328412381876925237793425504275359482305679040394786464591813716249608388703317247258247646679768786311543850974560528981253776256023752148672531854630633707026803624756353351188903859782241862760360106480136692934606502881371599703530123098128045616937495671998911611127297935278973696145850358072818905888348838696708709515595656312588097381706750383262794135842550409055776933118455516491249884997319162310198377789553778854531445787483321925650174393625370513113568)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [568963797815901824353210442796566525984039073398053075841663879408172038067246149968557851001709289126982,568963797815901824354181703122170905368831619999977694609134394909517181502165394543402295475033530809417,4660951431707867745092547521938891310948064314842823187795537452403763340134731769735282749056883586739846219,39666707295516715637780712738613000470435918679608128310029880327411253432568532767805447333262217716378890177702880337837284,8478221264718500142580586067417134916756865676932770787744345938688349040266931019556071065894336,1547507725215742118025555009304405632958984061685415362,15577732467927930598208705726168523,171958756401423864072477338948269013469526593679976046597098072165488951260579456930553494037044132584018131993198323772984245713,2562385147831052730516361044868998331091482086124554853738103116164632210831881390694868808658451237149875882441618603474,2618983257210600551123058102523333690703325,69453588600573953167968274447616608256769103830197080358873229604102283784450366036762752572295593440,826535263452210327648864169804203555235122565220603568002415471111201727988319392913511882477302716677603,2562385147831364646328135694594577402733243169948503186576630002397460522914038012206016842592348759673098859534990032356,16855307644432659436566724089511188530166267678353192440533869959062752446126989610957544720809445,4660951431707867745108463565450461870824025832948630709885460701622288663706266128246037771718353962582261223,5651749553597352106433415107183780813461134421130424238150338101766087296177844372536730281581723368600747496,26936159182021465998391956910685673,568963797815901824354060301149554905921696277531227328351485771955018590704577554813114089692914998427114,1225155440819264731777177854727458594930155,536890516940003334767844462983588268390362362519268132914472456642696712216067585395786241985334805011912718538620396,379282492154425413270753579483541769616372639153360366459731926832254608111843252148525542492726310117653504648658413,72302195819541390121968870812723072483123500899309746145367044984464747098507679135380879151561086408999867366894,4516285767311194678402851454447,379282492154425413270753579483541769616372639153360366460133783969906138743761196586080237443681530061265075534151152,44194838188904153883713558461274385285187052017960679463593854858942204034351900281712448501776163181514165698034,529502941446678412606473087697277979351908675531878160521754028157405361643701108199305290906268864029460796748709363,1104513790623116273063050930170096794651370762398711284,5659071313057130615134903126943694895901983124668753650502473166369298477812769488236776411606928290022379235514167442933,408833996801721272679962945127093136531802723853587809459224046241764027152565016095167068301382401897236380791193078,341204371401633878715980278515132461653965858374673554886431197305445313837616161704741984410412236084616970519546387566082244087,5527941436435529788316437313205450830354241307709499489462741554965614811067613963563800275841640847399108856700953804280,1408686132440353328580430692324647488849187882693081061089082095674455836465877109324049226006105100388842065297218483521556563738105,2562385147830997682055869534232898451026673517841679573775072456394623810980931374029170057123842369513477218099045449210,3712296990905672186214619145390832608710649670079013760888215467050838235044531602998627663445065853366434008135781957115,15253317367491976874770457809884024444214239286585702863073588753196087651791509198440323155607037,1077386674576124398235619397070485711019025748073493705745793823062350960318229055759980094526906737737214,94535326080635814203161263383296212390205510924957782203949799033484637533450661821801452953233905709941767683532857539356072155724462013951]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 45036739354679793551750210438672252301561098111022119496272052098863706908419931533085454119195066441683875240615509733993307212750836976582684344492189057739973148627380605961819187295265589213384809978540593738800568570177074586774374398734916658706362280629103520232739311072675096747183429619480203101923156299094152387664504413389002466174637912953262325207966065746589713422402370293825484067308953565864134252562766072688487362481072230936869181098186059423015553531005333804859786919006115908537725523934813385065462645879568581793275027050847554405547086805845032243023025906196997011243878425296526366174833490171972413836397374402390034491457666608592355032323516026389025169031449899542804428786557448854682996920340847171735280553904022877630008984316060720913639656887224423958000876949222630407684711896872274706475933814145511022997013683028483916187197281827329811154781871658754403771615609146771632498495861128178466775092411277320475017935455323233756321721581670459520984359304507803780105930349937613235188449867492116307452391293928530954081933034966523309593334025383938108111582251965954491793390740991382902936786003821972442011256468362956101866455246371246619001290358590510476072382049449126721891034947056199477730185497986757283536398311266924328215771413477114885998781912012256517683041596664982671038145395197679234060545505102909191475135597956112506162864475471649767648565116966426075062143723170378790586196160741495684053615668863164464192720428018091620546540999585429283148281913137605206349305106208020074181206061735279820912092397510251420394754153226182308453809189335680479185090947055741111768460770194833666499355832183721523992856583086444648459303740041510875851872101882562058649325763080140638590075623754305166210012324995708511575528306503894226579699926179859574141995473049468779116756804660912761474393841509325111980909081738673317908395454328088582090284966108124756911340436495178659875761592700000841310152279128490890769001087080798850387789333488998960394085841937699617013762520335877063404492587805983267774939285739640510109681374641285222281303035239055960347241086719451644488257595657088999273619768397485500877310516242453406390119897091949641771113783033305044065489077952911657971905184385556534300487727373229568037564182838842834904176303615673854225542940249658987115470965889196041619271354225830218087904363112222119269551746440683832411455124676846684772779911545254316910977464660651744826726258790496628697721706381802469442932027407886904987068869739309530195602144571044649907379549807401610113609323934850335731632630606674516381070674116753034509471922875966223391950587488413831979410125681150343515274720524988059391056868479327729449966533350804884081789487602229416740722760512330468188081956492746294894108189772349765246741670114623561798595268985584829691603785145781772059632504966726159633406420214733476527120757470028538085984970238621424281)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [27601649082140710003924519979902423811286922187274772228939745681056046165467291682043122239950483165327756192822335853673984,2562385147830997682055869534232898451026673517841679573775072456394623810980931374029170057123842369513513266688884325889,568963797815901824352117617424181068230971464201191099740616062797111496508052937441038815029148476620290,529502640778179365267567460607551704406642235157251891015696444716485958935037382551640407688318996850851866784939523,4660951431707867745091552086219778086209191188290136965254573538776953872661893642626130615921311760425008645,6770976878200507004099495279036035524486124054287184429075789367201265779468920424064095621345791115352194574,826535263452210327648864229101513930984361770643993821336539071796767782727900303075780534484207052897812,568963797815901824351996104274875254852942346545027975031353244861653586774022287131581562264890554564117,568963797815901824351996104274875254852942346143293463966605675976163063688731636501030813819192345738774,69453588600573953168235071181905628096781203613278527173966600941103090390901100741545984905885892119,561516770812749880994642775885586648229140927946016440737906448606197760024799388087695802615588661887775238653066776,69453588600573953168338820893862317332711977259878245616389311651127782821950730520579243596010602010,69453588600573953168235071181905628096778391373609383050177351021941026721069492979343062736824286748,568963797815901824351996104278494089019806102577500218369818199379281250032165844840567422578647812390429,568963797815901824354181703122170905368831621205279319494267908617474251224672623628961504614409757113886,561516770812749879627544286630704900045374137637208704188549785703611228709044859010376550167110778979128299921456671,4734189810298395324030925651488,8478221264718500142614057218212296629496491664786844636108181793630958836215872388277342314806817,69453588600573953168294392918058651295086166710674051227606024927811471163663476634478346232467144226,69453588600576937472037386722856032749438561555309853785479545370639346547027793970418540053522398755,69453588600576937350620580958747965816972192378839922120329117929880626468789518361737022228196867620,568963797815950714213231908623895446323701927658024692120473835954118477079469700256840551591999311035941,568963797815950718191939231507629097278168606776934404278711415256410890400444344970897665221488522935846,676028851321021334838230157274755819905351789910861588469571678921047010057666418222537818553233989114561146497646119,690804603644669264542834797312309675082256692137286130970052288947639155721977872201818168398815832479863631994011176,561516770812749880994642775885585919543027239831665594343556926881420267977796721969645711485208748731213541579800106,620620080775840645785502497244206930445568099512863678614682933904557161121487712312977963544339703405955505140645419,68544527687103256857229462169246241051628922044005496873766233715302029634802898596300355310931188175456474086956,4660951431708034627252741521014585513008082070204613929834485434007170882701092045868494490211969570181332526,8807608129509460723037408111463406381901797689061557476784612813985036426314378133228798199091524995528113711,4660951431707867745112939899685183999205423266957017677668843278411474651975398693311230058956320042630889008,4599945386498047013908842796078733545128842506121781191811619221695893508622093691042588575261187157989706990026940857907,371650791369757827897403438215098340297189725071663991233118808216295567026884235073969944369439538789444024748617679434875518517,39668018690325772706681585828559988727359494472101576782614086074743277119310495798457491461286559393342059075700900998790715,620620080775840645784935125687792442104459110788831486550658631391346728519351138960584465656802620134419094598434364,75759250501384473033948279461684518208738068681071341948888538225426368144434964782538192411669787196760615140925,373700230167263002807307021021017340007026050505765269819966423215553633490478031807570000133932929791431518662595433927714913854,592299588153683067879235775963821721438635957188635902892050890609469063114563682779530275790705678845875216713891392,4660951431707867745092547521938891310948023874922822461835845451881132810688721314018648938198161931324472898,69453588600573953168235071181905628096778391373609383050177351021276006817492224321755936723881279043,1075146929833946595020740559386810003879432645498177551355958686654241150491819918590432634498066703040068,591068576128544786375659087866684358732028046049467232090327540548707106685760993549079825840947159484265233150754373,72151889094243864628509955380387620345367103973063035968701713031656680644265447101288911383593704471651818782278,620620080775840645785502517615563890253311780509060477225984269265799813524918098637616903198535934393428055064428103,72151925796941502243122447248986808274775418601859812480643081237309598380409663761047614506349309721494423715400,8825951638127611078502792926117149837036517443706361153601885155780575023325611764151568332735353749787229769,620619780107341599813061336034309188497738234158111159397095565733637169766055720130314874042242525132289611596414538,94535326080635814203161263383296212390205510924957768278231372301845180574117491961995144320898191397734384999927010440970378402278666255950,5659071313057130615134903126915166942970310208310059746564215250075071548354581029579490944022562616272315858320533601871,39666707295516715637780712738345969485437775910182084911022640127259621924790689422967174536495062719346827412515645942775377,38182514128550852567802224367111785704683266572882687102332003298955096153615230486538420612664404067781041045074,592299588153683067879235775963821721438635957188635901245742766156485529593857947506727990127976449706317937322868308,87978766702673251161179746381392769322284757449666728166090963341386125550759979711287852598343133619494442024424437098952330026376161778259062526426709,21807690629741954180528346854096181145829022051248404759451477289563388701217996189903791559057276666685966279624015621459064465565793884,1408686132440403765612039758373524812124359516449158080307989813568875134525875779302375743319145026810702168344184183005211527331425,2661934865112383675513707808406020546186040467447816569322607852959388159245014066181153946171906518997683916479009156649664724975215,171958756401416475294438393308011698911125124743358093140285231973229853268585897518237173603697162086372721957102048654789820029,341204701929618273840279758953643060884357529570829681954138791367175961050859505613520479307768919963339698975254386175306219155,11988526657905953159282339760361469594409971778980186507921701490199059024885675016538711341698722099207214255453022121787901005915114404233716285224,1408686132440403765612039336331703809334178708478636825954329154272849154109110911676855920893381865142749029044352540409763960307536,55317535860921028050998143044367059428569518665199089448009672278173614201306270777665910554015093375154534858603,38182514128550852567957057502272976045950021623056814417377006048716918378140509015975014873141322725315666100161,4660951431707867745091552086219778087755303696314047375040244121921020232800712454611379192986399258659897315,249128033890297991573259593599081409650934717602700535487644529439285045374588862058158671588204774698941522329439170955281809398,21807690576942091841313610758608801662635533562154603380034968107711911808890292530672784097636039498482847657762507848240809437619666943]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 10958851893603613430852540947922870762615179542552557231199013498485277028616632045166155244797698951426386327504891861978160570712754246446645259633586047553742890964336485122307747323554848557000642624394367526061267701991258709070939138938938948864727361618374058937223171840577672349881565334432394621546852937436958852933770053440045709706401224810640105213989557856191348253252480251088158837773392296820542000313063605270319009175691247903407259110946714917658490491650042204284724254416766903862074311126126978212933270994747021699138330827383235607878588582283471225347817951509383259998362170057425851027380703386718611527774479077829381045038647266977866440132587429689478497825344402163625399510184143092594486284742100453126340701163273942293460221435647897134091759539181168964543628686085692427268866462011451235148604790023413050848012216405633857886474358017315859368171594908628913299878785153101366096891403268306870609183534221910898351256985220378613124407998005488847357611349864381756370682229507639398461178834912885348876938887176144931300444438015046139294992296663792764829664088430900352297514471853222539091671184805286001270429706364093711047913633879090291823817214974921891138898421617108374867066309325162464098481228977150673267507171593231071955836606576189880398043306185223613315573074783012831755142979133086631529733006629040632069933943123720608484409446787837470058634634002232047172797544100460872927604364619639345647773819730295129917835712774367643046750975896732033155168219456030853606837920224849254645574652050394010541953329652448432351147223270565358613706622016940826606022765461189050752236882500065303220518873937768769862929711199169378191493403945608660676803872750839483397683708788174616671624398415765014464386828593132074459828713400107128577398137403857146285235695344703889473946110824251269445917536244157745194283002760526140191750183255341255887525333152373921846863539633448393311753623620020699859167687652911659209961682993333003357184030524300620132524649140180047683286336041859969058606305476404478160039152122388588917864818318482053289739968288123464929888704856666160770144975455669703279091364632519640943760814196554558893019690949263766552775939739491044185623419128593222864797427944323304130844989552327330620386134817233628251771369639068791856823781385224981175448639080091326428184015357772875771322828302810366630548223912122274231610265702479336774621621470070500002203851161435849103466259302227367052253664208587573586697317634777871622133321043860547727521426415631697569905513677369102470007753153292906471268168909563939698709777488190894751933841726798707495077092966438880536889898750657567374075585835766795290889554113320871166947323090816722031330612483454997041942668333270959584243438420390429125666996288843007509595134336644889099469684414969272277432876230715984321071029768281159465446555660767186359997040566170203907515759727370616776456457122476012643963138444355569449859851884971546877157026517551422106847737703961623814930506870021165930346114610)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [46299132343069509056657060934256469482217438813041771911559122069528592341989698967510601057899772211672809324735,4660951431707867745108959188740414270139313257019996807135736209088582535755617783301686648793440389207015705,69453588600573953167983107595725228055536700910230478162688635535308592596226895588815100228145365275,2009173982757597765012458989282091300143424,8478221264718500142582395318811467982310702264548768856103045704052839750823752483966499936125251,336554774872716042488279799884066789644529134988280414482279482489229206438212,312791155741099783507594830645329017272174239655266256705972588586390700125594026381680233552758051166505399281107394,291106575314671762357056818597677194443436427138634041823295866153822187673290502806491970886402514729954186692926111192902123983,12316335193100725526345733352187389763781402631704467426962277072014316501260127332051141592728016,8478221264718500142582395318811467982310358973573531536304553282198690251748645478406639449129425,8478221264718500142582395318811467982310358973573531536304553282198690251748645622541620613333458,45998518892474457802732679559608596122213122260630427571935720935059211658246375663318870853641639067979702452692,4660951431707867745091552086219778086209177701732776365476926097414371923124375649880618787913256127042798037,4660951431707867745091552086219778086209177701732776365476926097459142194240368217909233931037687883740856790,568963797815901824351996104274875254664206262418551802426382580250777822647018511948317723144936977711575,453161253772665061793776751146341871180499227304567109483424739630229276738834418877175263549678702574736304194568664,5394877708606464097133002741854783360008185060786215754833234235710718261924250945817541708044279120734044633,3369341928972254639150942380359182594151235618563814969352996298957036885433019004150337577154060885539430463039885918682,80389942357040406720832031098824491500976459097656842393178257878285645371124190181627025149271327196,529502640778179365267567460607551704406638615991828170787304246155506969027827229803608438704603677057355604794917341,1034939119228332536935333526844033721616517618565106754295421474613636453119411170668322079220,69453588600573953167968274447616608258415813787234860233319487898151072604219335253160868593914724853,8478221264718500142606820212634964367282861769199038961665844841443248307300825568093169111908854,1034939119228332536940192531520055740905333455174175370618674535355310222592551838566137840119,8478221264718864437504563808942386810234199408607159885922796065751873326359259800133275941454328,82523053139773112162869892245453591297040013416853221248727011587041871344929982693180854621642614915505078780409,84326733843343416081889013343787802134064537614414810909430211053178607876218001977760975452402117279433604841978,75759287204082110081238097808130728814156262147566367018393912830146137832212855506955286383252199179591304200699,117846611018949485925711131738213757382652297988503795497244854055436689602227555809165448384807551484,8367251914929596784329768331206816534622671147949889755098417201574954789404650707524763497710383475575603709,568963797815922195709563173951975770630869393335524161356748710205953476892223118698212500303372317999614,4842287437783907801108592020087889248945250790051462009596446054045810195228332006647643000387839219507348827225419006463]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 3687781366140810882797684507579915026026977553268455279543044707954973716295435473483181101262931606391132550273999074308464984489813717272203249910317783022483408178826346148263047294614023617798348771305161348820232028452406932224675400755189433173802513453131599841218536519182954455569616384732638252161071864951534076912004530249147036021065713923822231936988427737812629578045342625901579686393905941377752577566885021943520546377239748953011670403189261755531218261813068856112468170469807307962842967641842695054200426831329299373045211162222882627576372447937782477831042622115740217797472916678164949179791185296124448997723976311656631735389598956625954730298820731042035071252863441517046929192768072679627484995008187254937239754104650825913337743570624662297943288181133171271206072460264360287072113716395986762188924368422279726699168979625406157980505044624081953516983844604346104780792529603542569527420288442244247099700237646359867966523532284819155662000006761964662799157975515319630738143390539025677616693786430249457888405707114090951118538858400499289413316762025575467017858589875087735801403697357560038601308914218251071827028275232660047758568443089517267679646370246581556610102414656454182816547874426043657561077039565072159501620271245972427097839921642440488095213369732596940481948477577657893735914975720244755344268185139581148503268478033706302943854638592808247339797740160573865565807000690954633048641017994871051866637846948860479528766247504942694811617497695851155102642296389186924499837676813202085653488270565974099598792276314720801413403000997896557506162046862546058376432002909699859632804420198420627965039371650415557579566246795789763676388849590645821211636041458943373318269983785022040732511287699095181996416131093022946425021429585070209662097902584086117953620105732699444103910686381286443332659845209604757013863106123900091135643827184220638020564907564782829413543921459451527005985269197195680203413932006749249677759994322091857776726506659728624591936955827756517232675762954834363539926994569634091364926337382954904969218531898780928713951001553584783527460296964884933794786291052096073112823908549656833277024427894182108071447647224096009030480078017314402830783194138892759373141859608694608340103713754352341811892570983998758857073900417679784271296281655648067795925388106422011102755856662378822929048469993047174108789485656464747512758951534936885344625590020181711180522988752969683103385909131321271020443749604295926522728104327596082202723958673974560677119064102849993834291653222909128905476285093795414611554574152529020174600369353225277877716470595033571391216507446532140749909968978917295894193275230344707910095772361545209159201298026693286353330254034929627011981854207260478031538947145138624851357507830740813604658013999576797589769004195430110464276063970074924777669958854138366161629843669108284028904357229189310750357278202530079122000694351968299660223098681564828)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [1077386674576124399231297964613909892216371758264936664258042621555245974526794724565970516998570834510341,8478221264718500142606820212634964367282518478223801641867352419670535456979584386183632714318346,69453588600573953167968274447616608256769103830197080358873229602770540759966240010999317425991827983,171958756401410318430320118342302844733669785357366566288642524619506315102072878217588425248760840468990205879438198347225219604,38182514128550852567798149299723397619287536718666345596718903202914205423318066369727942539929617912870247449476,1034939119228332536935333526844033721616517618565106754295421474534408290605146833074778129348,12316335193100725526345733462615331312430423230660561223394684311232060055986312214651529173517255,4660951431708034627252740063827629097730604659269544683113948487096455293538764751476292858899427729673929707,6752628889272586432006609319053991191205586014630752942240296949059121402748366531032576373070066655426626559]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 55986000208149734066685096223588376348493537521177784008242143544586323394710300302432508249114619193176887783479114498835006209096965163621455012512665151567241984014835602969540595030972078425542614596920584493550231020577330829126824113601042860752332181966960825379583700998817797815952591249024354003430576797217203227632233293381946636006106974325136578695188266988429811168886562558039226368351463261237863130887806879859866697574063551213847199408280040027597540498984461925268093074530024869744630717500731481642500525002744939825645521461019164775120232387157894939427516018916544432737155928426786306705699457001250564560797744733343463107832736838286456858254696491617366377723581549972774844179856496299723706887350104314826396833431673320816522796472239127986875813135539194153553959930720513062528865553775203857783455205525807304663795554947575883913557103561602484136371180835368716443517139641642433955520637433303036262968324938973849575567619406647239195172963438003196496411013040899713847063176415498188394668029352905109585680613312914140958757056545417911133101569652039610337323356940267520568354346370248075506024035971079293248561851492489189028616825848471327205015390368319759524346542038631403019078142746304450308416409936091864559343562836043024885088986414597811494136622512464001943315810614352782878511864183595684626513505311660123882482305665032784225563790627873891363119538656667931462317954985057807103693128958052932131769913111915387986298363164425535528444661719007390363361738429970840904691968185173196546116568135152133621270979253890166532433594789369659452592031564996299200492018786950480875872052312417107416258228159244506276885805314064192801191778973340891843593320965266131203363327009284643917248325063862814266369070673124553264831325533083834219468505604992652680836736523822813465270393685035257417707226148647526105494541100156880767600295526060123172090780346769079935578898514402345163320611294905389466183901313749576744687776614299989469022830419070898005108585467035736221927478638587928483643229926580735522474329345901687645445441687941557533185960502421732269156736072555666617488104310212908437353287506417062653134692688116481911502308407205540943704131414644094777964165105368890980761898511244957041113355611676592647624624603517256063215419552109723014365449404427748683484741887243819547897225243747367515997009120424732893187649309494850168661447069123922326320638708420606134711274865301655650549900187453661412210908630353347337966640719227748335879744311008143905759906889626894952593809539860269848975803772535204831437679730685944440280190947475407169449195979801495783288964164341342479386528993513403669010046933506781328160204470214627937793812129230636149581256394680180869561054453986158604693189323368969900056575617924954152351373741509636998660034826195649193148794075378)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [126335341702677311637613955913578335158266310859998383092702816692656273818042161246094446]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 111 s26 17408 (Replay.Compact.unpack 111 17408 309144537417140391722591407514704867932802673613501545569784802817499598447629530375078702276676665852745866938128670668380505286220745615722286171777189884035649886043397972952277321735374646418529225088257189856567561711661541643665343922287750539778139742281974302685335833761246340256399854740055698552193418655466619136802658926058139213048981054611500879987091364326053884415622840955036268339582479064620691240533485141296213827199485860252159636115171881312064695065408468428832638361943086779283798163933938533180700883820128506133685815525409122617338192907535585216605350143780261660)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 33471151064761179411132397774878294805960229729831454953202135278418819022856 := by
  have h := step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))))))) 17518
  rw [show get s27 17518 = 33471151064761179411132397774878294805960229729831454953202135278418819022856 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 33471151064761179411132397774878294805960229729831454953202135278418819022856)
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
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b80 : f 80 = false)
    (b86 : f 86 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b124 : f 124 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 33471151064761179411132397774878294805960229729831454953202135278418819022856 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (33471151064761179411132397774878294805960229729831454953202135278418819022856 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=46 ∨ z.val=77 ∨ z.val=99 ∨ z.val=108 ∨ z.val=113 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=160 ∨ z.val=173 ∨ z.val=225 ∨ z.val=227 ∨ z.val=249 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b23,b38,b49,b54,b56,b61,b63,b65,b76,b77,b80,b86,b112,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have b76 : total t p u 76 = false := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j1.mp (eq.mp z))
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
  have b124 : total t p u 124 = true := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b23 b38 b49 b54 b56 b61 b63 b65 b76 b77 b80 b86 b112 b113 b124 b125 b127

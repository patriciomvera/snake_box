import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589))) (.fork (.fork (leaf 4342021) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 21442020302851) (leaf 653673446877058981934644903940))) (.fork (.fork (leaf 4227337) (leaf 14844413698051)) (.fork (leaf 41233498071043) (.fork (leaf 42334217674757) (leaf 42334217805837))))) (.fork (.fork (.fork (leaf 25840603750407) (leaf 668530540958528860065840054278)) (.fork (leaf 4210959) (leaf 4260111))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 20, 36, 68] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801122309)) (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229))) (.fork (.fork (leaf 48933971894293) (leaf 64327134912533)) (.fork (leaf 4342037) (.fork (leaf 17044108140551) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959)) (.fork (leaf 48934106112023) (.fork (leaf 4210967) (leaf 31337759301653)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31337759301641) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 693292363247137775041065943048) (.fork (leaf 35737953378329) (leaf 53332286906393))))) (.fork (.fork (.fork (leaf 4342041) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (leaf 51129237069845)) (.fork (leaf 703197093815532109814848192524) (.fork (leaf 4243741) (leaf 17044242358287)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 35736342749209)) (.fork (leaf 53328528793625) (leaf 53330676293663))) (.fork (.fork (leaf 53328528777241) (leaf 53330676293661)) (.fork (leaf 53330676293657) (.fork (leaf 70925010083873) (leaf 29140078338053))))) (.fork (.fork (.fork (leaf 30239724199943) (leaf 56628540203047)) (.fork (leaf 56628003266567) (leaf 34638307647527))) (.fork (.fork (leaf 32438747504683) (leaf 95111044505643)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (leaf 95115071070253))) (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))))) (.fork (.fork (.fork (leaf 95115071037453) (leaf 96214717030447)) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 35737416622125)) (.fork (leaf 62125695688749) (leaf 62126769446957))) (.fork (.fork (leaf 32439284441139) (leaf 31339772813363)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))))) (.fork (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 66528305684533) (leaf 4243765))) (.fork (.fork (leaf 65424633258007) (leaf 65425170161687)) (.fork (leaf 767577834835439090877182820374) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276902)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 11, 59] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356228151) (leaf 4210999)) (.fork (leaf 35737953558581) (leaf 31339772813337))) (.fork (.fork (leaf 66524279136309) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 66524279136281) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 66524279119897)) (.fork (leaf 66524816023577) (.fork (leaf 34638576115739) (leaf 32439015923739)))) (.fork (.fork (leaf 67623924949019) (leaf 35738222026797)) (.fork (leaf 33539064504365) (.fork (leaf 68723570860077) (leaf 35738221977645)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723570810925) (leaf 68723570745373))) (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 69823350956091) (.fork (leaf 35738356211759) (leaf 35738356211743))))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 69823216607263) (.fork (leaf 70927023349823) (leaf 792339658304644127970357018656)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342085) (leaf 817101480593356630685620125706)) (.fork (leaf 4211019) (leaf 4309323))) (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)) (.fork (leaf 822053845287203943693542834188) (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116))))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117)) (.fork (leaf 4243789) (leaf 4309325))) (.fork (.fork (leaf 4342093) (leaf 62128917192781)) (.fork (leaf 831958574674831012416107118608) (.fork (leaf 4342097) (leaf 836910939368709853920291733522)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 56, 8, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4211027)) (.fork (leaf 4243795) (leaf 4391251))) (.fork (.fork (leaf 64327672045589) (leaf 64327135043605)) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062539150880236142612) (leaf 841863303177095435342177665044))))) (.fork (.fork (.fork (leaf 841863304062557166928214507588) (leaf 53332555800661)) (.fork (leaf 66528305946709) (.fork (leaf 68727329235029) (leaf 4342101)))) (.fork (.fork (leaf 4391253) (leaf 52232641470487)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522758)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 58, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 10] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 46, 58, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 11] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 53332287348821)) (.fork (leaf 66526426882133) (leaf 48934106603545))) (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 66526426882073) (.fork (leaf 66526963769429) (leaf 53332287332377))))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769369)) (.fork (leaf 52233044189211) (leaf 51133398278171))) (.fork (.fork (leaf 51133398212635) (leaf 52232909905947)) (.fork (leaf 52232909840411) (.fork (leaf 50033349713947) (leaf 67626072629275)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332555817045) (leaf 53332555817037)) (.fork (leaf 68725987057755) (leaf 53332555767885))) (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725718556749))))) (.fork (.fork (.fork (leaf 68725718491165) (leaf 53332690034775)) (.fork (leaf 69825498701915) (leaf 69825498701911))) (.fork (.fork (leaf 53332690001951) (leaf 69825498701855)) (.fork (leaf 70927023611999) (.fork (leaf 53332690051161) (leaf 53332690051153)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332555800609) (leaf 53332287299617)) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (.fork (leaf 871577492225609516479488393296) (leaf 4227425))))) (.fork (.fork (.fork (leaf 4260193) (leaf 4325729)) (.fork (leaf 4342113) (leaf 4366867))) (.fork (.fork (leaf 4391265) (leaf 124801482793059)) (.fork (leaf 124802288099427) (.fork (leaf 124802288115811) (leaf 876496006111077417330701516834)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (leaf 4358499))) (.fork (.fork (leaf 4391267) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 64328209031237))))) (.fork (.fork (.fork (leaf 61029942616163) (leaf 57731273482279)) (.fork (leaf 66528037642343) (.fork (leaf 66528037642341) (leaf 891386950410734484999132217384)))) (.fork (.fork (leaf 891386950410734484999266435112) (leaf 891386950410702958152473182248)) (.fork (leaf 891386950115555052973120356392) (.fork (leaf 70926621089897) (leaf 4276585)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60, 36, 20, 116] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 36, 20, 116] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358505) (leaf 67627280851043)) (.fork (leaf 67627415068771) (leaf 61030076801099))) (.fork (.fork (leaf 67627146567755) (leaf 62129722712109)) (.fork (leaf 59930564993069) (.fork (leaf 62129722662957) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 62129722466349) (leaf 68726792429613)) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (.fork (leaf 69826572574827) (leaf 62129856929839)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574767)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 70927023743087)) (.fork (leaf 62129856946281) (leaf 62129856913489))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4260209)) (.fork (leaf 4292977) (leaf 4309361))) (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 4391281) (.fork (leaf 65428794531939) (leaf 67627817787491)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64329148555347) (leaf 65428660183123)) (.fork (leaf 67627683438643) (leaf 68727597867123))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))))) (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329300533) (leaf 68727329169461))) (.fork (.fork (leaf 64328208916533) (leaf 921101138278638931019851006004)) (.fork (leaf 4243829) (.fork (leaf 4276597) (leaf 69827109511283)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528440377431) (leaf 66528440377399)) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (.fork (leaf 69827109511223) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 69826975162423) (leaf 69826975031351))))) (.fork (.fork (.fork (leaf 70927023808631) (leaf 66528440393833)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4276601) (leaf 4301323)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358521) (leaf 4391289)) (.fork (leaf 69827377979507) (leaf 69827377979499))) (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 137997233135739) (.fork (leaf 69827243696187) (leaf 137997233119347))))) (.fork (.fork (.fork (leaf 69827243630651) (leaf 137997233119339)) (.fork (leaf 137997233119323) (leaf 137997233119291))) (.fork (.fork (leaf 70927023841403) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 69827243728991)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243532351) (leaf 69826975227999))) (.fork (.fork (leaf 69826975227967) (leaf 69826975096895)) (.fork (leaf 69826438225983) (.fork (leaf 945862961526514563876414799934) (leaf 4211071))))) (.fork (.fork (.fork (leaf 4235779) (leaf 70927023841401)) (.fork (leaf 70927023841393) (leaf 70927023841377))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743073)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 47] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [55, 47, 31] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (.fork (leaf 70926621089889) (leaf 70926621089857))))) (.fork (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4563499) (leaf 4571523))) (.fork (.fork (leaf 81922811273347) (leaf 960700713901814876047806603268)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4538757))))) (.fork (.fork (.fork (leaf 4571525) (leaf 78624276406403)) (.fork (leaf 91818415939715) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 109412615250051) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 110512261111943) (leaf 92918464454789)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110510650499205) (leaf 110512261111941)) (.fork (leaf 110512261177481) (leaf 128106594902153))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 95117487743109))))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 96216999387271))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 131405532487823)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 79724190736521) (leaf 88520417992841)) (.fork (leaf 114908697059465) (leaf 114909770817677))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))))) (.fork (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 4424081) (leaf 4456849))) (.fork (.fork (leaf 4489617) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 99516339626117)) (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724))) (.fork (.fork (leaf 134704470073493) (leaf 4440469)) (.fork (leaf 4522389) (.fork (leaf 87421711769627) (leaf 102814874558491))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4489627)) (.fork (leaf 88521223397525) (leaf 103914654638235))) (.fork (.fork (leaf 121506840682651) (leaf 88521357615247)) (.fork (leaf 1030033819615609697566438064160) (.fork (leaf 1030033819615609698665949691936) (leaf 1030033819615609698666218192928)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 94] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424097) (leaf 4489633)) (.fork (leaf 4538785) (leaf 4571553))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 1044890913106887354177939357734)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101717107876007) (leaf 105015642808487)) (.fork (leaf 4407719) (leaf 4456871))) (.fork (.fork (leaf 128104447402121) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))))) (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 136904835539113) (leaf 4424105))) (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 129204361732267) (leaf 129205167038635)) (.fork (leaf 1054795642494563965795006758954) (leaf 4489643))) (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805))))) (.fork (.fork (.fork (leaf 97318390243373) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 93, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4424109)) (.fork (leaf 4440493) (leaf 4489645))) (.fork (.fork (leaf 4555181) (leaf 4571565)) (.fork (leaf 96218744414351) (.fork (leaf 131403384938639) (leaf 96218475782191))))) (.fork (.fork (.fork (leaf 131403384938543) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 4489647)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555183) (leaf 97318524526761)) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132503030833297) (.fork (leaf 102816619602099) (leaf 133602945179827))))) (.fork (.fork (.fork (leaf 133602945163315) (leaf 101717107974323)) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 4424117) (leaf 4473269)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 121, 25] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522421) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203714614))) (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 4407735)) (.fork (leaf 101717107974313) (.fork (leaf 136901614297269) (leaf 136901614297257))))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 1089462195056333739223231430712)) (.fork (leaf 4473273) (leaf 102816351084699))) (.fork (.fork (leaf 103916399665325) (leaf 139100905971885)) (.fork (leaf 139100905906333) (.fork (leaf 4596271) (leaf 124807791796355)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96, 76, 124, 28] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 1119166712108040132263515553860) (leaf 1119166712108022117865006071876))))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 121510330736837)) (.fork (leaf 4424133) (leaf 4587973))) (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912858284231) (leaf 119311441666247)) (.fork (leaf 128107668906181) (leaf 119310502109321))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))))) (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)) (.fork (leaf 4424137) (leaf 4456905))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4587977) (leaf 120410416455883)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)) (.fork (leaf 114912858317003) (leaf 4489675))) (.fork (.fork (leaf 4538827) (leaf 121509793849541)) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))))) (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4538829)))) (.fork (.fork (leaf 4587981) (leaf 131405532717255)) (.fork (leaf 131405532717199) (.fork (leaf 131405532684431) (leaf 1143928535577249675704961974350)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)) (.fork (leaf 4407759) (leaf 4489679))) (.fork (.fork (leaf 4587983) (leaf 114912858317001)) (.fork (leaf 132505178595533) (.fork (leaf 114912858316945) (leaf 132505178595529))))) (.fork (.fork (.fork (leaf 114912858284177) (leaf 132505178595473)) (.fork (leaf 132505178579145) (leaf 114912724066449))) (.fork (.fork (leaf 132505178579089) (leaf 132505178546321)) (.fork (leaf 133605092925651) (.fork (leaf 1163737994057491022556762914902) (leaf 1163730740281207899548793618518)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905775325399) (leaf 4522455)) (.fork (leaf 4587991) (leaf 119311441764553))) (.fork (.fork (leaf 136903762043093) (leaf 136903762043081)) (.fork (leaf 136903762026697) (.fork (leaf 1168690358751333830316596068440) (leaf 4538841))))) (.fork (.fork (.fork (leaf 4587993) (leaf 138003542139035)) (.fork (leaf 121510733455565) (leaf 139103053766861))) (.fork (.fork (leaf 139103053717709) (leaf 139103053652125)) (.fork (leaf 1178586625400023222798062420060) (.fork (leaf 4440541) (leaf 4563499)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 127008962797667) (leaf 127008828317795)) (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4588003))))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 131407143526599)) (.fork (leaf 131407143526567) (leaf 127008828350631))) (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 132506789388457) (leaf 136904835899561)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (.fork (leaf 136904835670185) (leaf 1208304440598833875863278780520)) (.fork (leaf 141303956250857) (.fork (leaf 4588009) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 131407411962059) (leaf 129207851638955)) (.fork (leaf 132507057873069) (.fork (leaf 130307900154029) (leaf 132507057823917)))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 132507192090831)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507192090799) (leaf 132507192058063)) (.fork (leaf 132507192058031) (leaf 132507191861423))) (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 1223161534459014884902751813742)) (.fork (leaf 4555247) (.fork (leaf 4588015) (leaf 141303419363561))))) (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (leaf 138005018599603))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320629)) (.fork (leaf 139104664576181) (.fork (leaf 134706483601589) (leaf 139104933028053))))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641074869)) (.fork (leaf 139104664461493) (leaf 1238015001726190974494014079092))) (.fork (.fork (leaf 141304224751861) (leaf 4424181)) (.fork (leaf 136905775538359) (.fork (leaf 136905775440055) (leaf 136905775308983)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135805995245751) (leaf 135805189939383)) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (leaf 139105067229371))) (.fork (.fork (leaf 139105067229307) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 141304224719069)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 110] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4440573)) (.fork (leaf 4465183) (leaf 4432411))) (.fork (.fork (leaf 141304224751857) (leaf 1267728283084202655529647472768)) (.fork (leaf 1267728283084220674326203465856) (.fork (leaf 4424193) (leaf 4456961))))) (.fork (.fork (.fork (leaf 4489729) (leaf 4555265)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1400875))) (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1613893))))) (.fork (.fork (.fork (leaf 1630279) (leaf 1663051)) (.fork (leaf 1679437) (leaf 1712209))) (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1876069)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1941613) (leaf 1957999))) (.fork (.fork (leaf 1974385) (leaf 2007157)) (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701))))) (.fork (.fork (.fork (leaf 2105473) (leaf 117110269976631)) (.fork (leaf 138000991215671) (leaf 9663807499))) (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 11678081070) (leaf 12080734260)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 52 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 26 41 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 11 0 (by decide))⟩,⟨(jointC h 4 1 11 0 (by decide)),⟨(jointC h 4 1 22 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12214951990) (leaf 12885426187)) (.fork (leaf 12886040640) (leaf 13422911560))) (.fork (.fork (leaf 13825564750) (leaf 9866182672)) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496))))) (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (leaf 105562780467216))) (.fork (.fork (leaf 9664225296) (leaf 109960827043856)) (.fork (leaf 112159850332176) (.fork (leaf 113259361976336) (leaf 116557896908816)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 26 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩,⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 38 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩,⟨(jointC h 7 0 11 0 (by decide)),⟨(jointC h 7 0 16 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩,⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 35 0 (by decide))⟩,⟨(jointC h 7 0 37 0 (by decide)),⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117657408552976) (leaf 131951059927056)) (.fork (leaf 136349106503696) (leaf 138548129792016))) (.fork (.fork (leaf 10201751576) (leaf 11678146606)) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 12886106176))))) (.fork (.fork (.fork (leaf 13422977096) (leaf 13825630286)) (.fork (leaf 16107331696) (.fork (leaf 16644202616) (leaf 16912638076)))) (.fork (.fork (leaf 10939990040) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 105563317338136)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩,⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 11 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩,⟨(jointC h 8 1 25 0 (by decide)),⟨(jointC h 8 1 26 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩,⟨(jointC h 8 1 55 0 (by decide)),⟨(jointC h 8 1 59 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 16 1 (by decide)),(jointC h 11 0 22 0 (by decide))⟩,⟨(jointC h 11 0 25 0 (by decide)),⟨(jointC h 11 0 26 0 (by decide)),(jointC h 11 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 112160387203096) (leaf 113259898847256))) (.fork (.fork (leaf 116558433779736) (leaf 117657945423896)) (.fork (leaf 131951596797976) (.fork (leaf 136349643374616) (leaf 138548666662936))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12885426211)) (.fork (leaf 12886237248) (leaf 13423108168))) (.fork (.fork (leaf 13825761358) (leaf 16644333688)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 105564793733166)))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 32 1 (by decide)),(jointC h 11 0 35 0 (by decide))⟩,⟨(jointC h 11 0 37 0 (by decide)),(jointC h 11 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 41 0 (by decide)),(jointC h 11 0 42 0 (by decide))⟩,⟨(jointC h 11 0 55 0 (by decide)),⟨(jointC h 11 0 59 0 (by decide)),(jointC h 11 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩,⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩,⟨(jointC h 22 0 25 0 (by decide)),⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (.fork (leaf 131953073193006) (leaf 136351119769646))))) (.fork (.fork (.fork (leaf 138550143057966) (leaf 100067638165556)) (.fork (leaf 105565196386356) (leaf 12080144436))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 131953475846196)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩,⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩,⟨(jointC h 22 0 42 0 (by decide)),⟨(jointC h 22 0 55 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩,⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 35 0 (by decide))⟩,⟨(jointC h 25 0 37 0 (by decide)),⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 105565330604086) (leaf 12214362166))) (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 116560447045686))))) (.fork (.fork (.fork (leaf 117659958689846) (leaf 131953610063926)) (.fork (leaf 136351656640566) (leaf 138550679928886))) (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 109964048269376) (.fork (leaf 112163071557696) (leaf 113262583201856)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩,⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩⟩,⟨⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 35 0 (by decide))⟩,⟨(jointC h 26 0 37 0 (by decide)),⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 26 0 42 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩,⟨(jointC h 26 0 59 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩,⟨(jointC h 31 0 35 0 (by decide)),⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 131954281152576) (leaf 136352327729216))) (.fork (.fork (leaf 138551351017536) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502))))) (.fork (.fork (.fork (leaf 14227767363) (leaf 14362001475)) (.fork (leaf 16107044931) (.fork (leaf 16643981379) (leaf 112163608428616)))) (.fork (.fork (leaf 113263120072776) (leaf 116561655005256)) (.fork (leaf 117661166649416) (.fork (leaf 131954818023496) (leaf 136352864600136)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩,⟨(jointC h 31 0 55 0 (by decide)),(jointC h 31 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 61 0 (by decide)),(jointC h 32 0 35 0 (by decide))⟩,⟨(jointC h 32 1 35 0 (by decide)),⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 0 42 0 (by decide))⟩,⟨(jointC h 32 0 55 0 (by decide)),⟨(jointC h 32 0 59 0 (by decide)),(jointC h 35 0 37 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩,⟨(jointC h 35 0 42 0 (by decide)),⟨(jointC h 35 0 55 0 (by decide)),(jointC h 35 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138551887888456) (leaf 113263388508236)) (.fork (leaf 131955086458956) (leaf 136353133035596))) (.fork (.fork (leaf 138552156323916) (leaf 116562057658446)) (.fork (leaf 131955220676686) (.fork (leaf 136353267253326) (leaf 138552290541646))))) (.fork (.fork (.fork (leaf 136355548954736) (leaf 138554572243056)) (.fork (leaf 138555109113976) (leaf 2629643))) (.fork (.fork (leaf 2629771) (leaf 2891787)) (.fork (leaf 3022859) (.fork (leaf 3285131) (leaf 3481739)))))) :=
  ⟨⟨⟨⟨(jointC h 35 0 61 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩,⟨(jointC h 37 0 55 0 (by decide)),(jointC h 37 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 37 0 61 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩,⟨(jointC h 38 0 55 0 (by decide)),⟨(jointC h 38 0 59 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 55 0 59 0 (by decide)),(jointC h 55 0 61 0 (by decide))⟩,⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩,⟨(endpointC h 4 0 55 0 (by decide)),⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3514507) (leaf 3530891)) (.fork (leaf 3580043) (leaf 3743883))) (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 18858770448))))) (.fork (.fork (.fork (leaf 20335165456) (leaf 20737818640)) (.fork (leaf 21543125008) (leaf 23690608656))) (.fork (.fork (leaf 24764350480) (leaf 25301221392)) (.fork (leaf 25569656848) (.fork (leaf 25703874576) (leaf 28522446864)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 21 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩,⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 37 1 (by decide)),(endpointC h 4 1 37 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),⟨(endpointC h 4 1 59 1 (by decide)),(endpointC h 7 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 22 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩,⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩,⟨(endpointC h 7 0 61 0 (by decide)),⟨(endpointC h 7 0 62 0 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28925100048) (leaf 29327753232)) (.fork (leaf 29461970960) (leaf 30669930512))) (.fork (.fork (leaf 30938365968) (leaf 33354285072)) (.fork (leaf 33891155984) (.fork (leaf 2302099) (leaf 2629779))))) (.fork (.fork (.fork (leaf 3088531) (leaf 3481747)) (.fork (leaf 3530899) (leaf 3580051))) (.fork (.fork (leaf 3596435) (leaf 4071571)) (.fork (leaf 20335231000) (.fork (leaf 21543190552) (leaf 22348496920)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 22 1 (by decide)),(endpointC h 7 0 25 1 (by decide))⟩,⟨(endpointC h 7 0 26 1 (by decide)),(endpointC h 7 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩,⟨(endpointC h 7 0 59 1 (by decide)),⟨(endpointC h 8 1 11 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩,⟨(endpointC h 8 1 22 1 (by decide)),(endpointC h 8 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩,⟨(endpointC h 11 0 22 0 (by decide)),⟨(endpointC h 11 0 31 0 (by decide)),(endpointC h 11 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23690674200) (leaf 24764416024)) (.fork (leaf 25301286936) (leaf 25569722392))) (.fork (.fork (leaf 26911899672) (leaf 28522512408)) (.fork (leaf 28925165592) (.fork (leaf 30669996056) (leaf 30938431512))))) (.fork (.fork (.fork (leaf 31072649240) (leaf 33354350616)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2891811)))) (.fork (.fork (leaf 3285155) (leaf 3481635)) (.fork (leaf 3481763) (.fork (leaf 3514531) (leaf 3530915)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 47 0 (by decide)),(endpointC h 11 0 55 0 (by decide))⟩,⟨(endpointC h 11 0 59 0 (by decide)),(endpointC h 11 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 7 1 (by decide)),(endpointC h 11 0 19 1 (by decide))⟩,⟨(endpointC h 11 0 22 1 (by decide)),⟨(endpointC h 11 0 35 1 (by decide)),(endpointC h 11 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 38 1 (by decide)),(endpointC h 11 0 55 1 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 0 19 1 (by decide))⟩,⟨(endpointC h 16 1 19 1 (by decide)),⟨(endpointC h 16 1 21 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3580067) (leaf 3743907)) (.fork (leaf 3776547) (leaf 3776675))) (.fork (.fork (leaf 4071587) (leaf 4137123)) (.fork (leaf 18859016238) (.fork (leaf 20738064430) (leaf 21543370798))))) (.fork (.fork (.fork (leaf 23690854446) (leaf 24764596270)) (.fork (leaf 25301467182) (leaf 25569902638))) (.fork (.fork (leaf 26912079918) (leaf 28522692654)) (.fork (leaf 28791128110) (.fork (leaf 29327999022) (leaf 30670176302)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩,⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩,⟨(endpointC h 22 0 11 0 (by decide)),⟨(endpointC h 22 0 25 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 47 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩,⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩,⟨(endpointC h 22 0 21 1 (by decide)),⟨(endpointC h 22 0 25 1 (by decide)),(endpointC h 22 0 35 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30938611758) (leaf 31072829486)) (.fork (leaf 33354530862) (leaf 33891401774))) (.fork (.fork (leaf 20335460404) (leaf 21543419956)) (.fork (leaf 23690903604) (.fork (leaf 24764645428) (leaf 26912129076))))) (.fork (.fork (.fork (leaf 28522741812) (leaf 28925394996)) (.fork (leaf 30670225460) (leaf 30938660916))) (.fork (.fork (leaf 33354580020) (leaf 21543436342)) (.fork (leaf 23690919990) (.fork (leaf 24764661814) (leaf 25301532726)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 38 1 (by decide))⟩,⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩,⟨(endpointC h 25 0 47 0 (by decide)),⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 19 1 (by decide)),(endpointC h 25 0 22 1 (by decide))⟩,⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩,⟨(endpointC h 26 0 47 0 (by decide)),⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25569968182) (leaf 26912145462)) (.fork (leaf 28522758198) (leaf 28925411382))) (.fork (.fork (leaf 30670241846) (leaf 30938677302)) (.fork (leaf 33354596406) (.fork (leaf 18859163712) (leaf 20335558720))))) (.fork (.fork (.fork (leaf 20738211904) (leaf 20872429632)) (.fork (leaf 21543518272) (leaf 22885695552))) (.fork (.fork (leaf 23691001920) (leaf 24764743744)) (.fork (leaf 25301614656) (.fork (leaf 25570050112) (leaf 25704267840)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 61 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩,⟨(endpointC h 26 0 19 1 (by decide)),(endpointC h 26 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 35 1 (by decide)),(endpointC h 26 0 37 1 (by decide))⟩,⟨(endpointC h 26 0 55 1 (by decide)),⟨(endpointC h 31 0 11 0 (by decide)),(endpointC h 31 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 25 0 (by decide)),(endpointC h 31 0 26 0 (by decide))⟩,⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 41 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩,⟨(endpointC h 31 0 59 0 (by decide)),⟨(endpointC h 31 0 61 0 (by decide)),(endpointC h 31 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912227392) (leaf 28522840128)) (.fork (leaf 28791275584) (leaf 28925493312))) (.fork (.fork (leaf 29328146496) (leaf 30670323776)) (.fork (leaf 30938759232) (.fork (leaf 31072976960) (leaf 33354678336))))) (.fork (.fork (.fork (leaf 34159984704) (leaf 2629699)) (.fork (leaf 2629827) (.fork (leaf 2728003) (leaf 2793539)))) (.fork (.fork (leaf 2809923) (leaf 2891843)) (.fork (leaf 3022915) (.fork (leaf 3088451) (leaf 3285059)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩,⟨(endpointC h 31 0 21 1 (by decide)),(endpointC h 31 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩,⟨(endpointC h 31 0 37 1 (by decide)),⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 61 1 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 1 31 0 (by decide)),⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 41 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 42 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩,⟨(endpointC h 32 0 55 0 (by decide)),⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3285187) (leaf 3481667)) (.fork (leaf 3481795) (leaf 3530819))) (.fork (.fork (leaf 3530947) (leaf 3580099)) (.fork (leaf 3743811) (.fork (leaf 3743939) (leaf 3776579))))) (.fork (.fork (.fork (leaf 3776707) (leaf 4071491)) (.fork (leaf 4071619) (leaf 4137155))) (.fork (.fork (leaf 20335624264) (leaf 21543583816)) (.fork (leaf 23691067464) (.fork (leaf 24764809288) (leaf 25301680200)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 0 19 1 (by decide))⟩,⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩,⟨(endpointC h 32 0 35 1 (by decide)),⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 22 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩,⟨(endpointC h 35 0 47 0 (by decide)),⟨(endpointC h 35 0 55 0 (by decide)),(endpointC h 35 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912292936) (leaf 28522905672)) (.fork (leaf 28925558856) (leaf 29328212040))) (.fork (.fork (leaf 29462429768) (leaf 30938824776)) (.fork (leaf 33354743880) (.fork (leaf 33891614792) (leaf 20335657036))))) (.fork (.fork (.fork (leaf 21543616588) (leaf 24764842060)) (.fork (leaf 25301712972) (leaf 28522938444))) (.fork (.fork (leaf 28925591628) (leaf 33354776652)) (.fork (leaf 20335673422) (.fork (leaf 21543632974) (leaf 24764858446)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 19 1 (by decide))⟩,⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 26 1 (by decide)),(endpointC h 35 0 37 1 (by decide))⟩,⟨(endpointC h 35 0 55 1 (by decide)),⟨(endpointC h 35 0 59 1 (by decide)),(endpointC h 37 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 55 0 (by decide))⟩,⟨(endpointC h 37 0 59 0 (by decide)),(endpointC h 37 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 22 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩,⟨(endpointC h 38 0 22 0 (by decide)),⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301729358) (leaf 25570164814)) (.fork (leaf 26912342094) (leaf 28522954830))) (.fork (.fork (leaf 28791390286) (leaf 30938873934)) (.fork (leaf 33354793038) (.fork (leaf 21543682132) (leaf 28523003988))))) (.fork (.fork (.fork (leaf 30938923092) (leaf 33354842196)) (.fork (leaf 21543698518) (leaf 23691182166))) (.fork (.fork (leaf 26912407638) (leaf 28523020374)) (.fork (leaf 30938939478) (.fork (leaf 33354858582) (leaf 21543911536)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩,⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 21 1 (by decide)),(endpointC h 38 0 37 1 (by decide))⟩,⟨(endpointC h 38 0 55 1 (by decide)),⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 37 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩,⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 19 1 (by decide))⟩,⟨(endpointC h 42 0 37 1 (by decide)),⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912620656) (leaf 28523233392)) (.fork (leaf 28925886576) (leaf 30939152496))) (.fork (.fork (leaf 33355071600) (leaf 20336017528)) (.fork (leaf 21543977080) (.fork (leaf 24765202552) (leaf 26912686200))))) (.fork (.fork (.fork (leaf 28523298936) (leaf 30939218040)) (.fork (leaf 33355137144) (.fork (leaf 21544009852) (leaf 24765235324)))) (.fork (.fork (leaf 25302106236) (leaf 28523331708)) (.fork (leaf 28925984892) (.fork (leaf 30939250812) (leaf 33355169916)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 19 1 (by decide))⟩,⟨(endpointC h 55 0 22 1 (by decide)),(endpointC h 55 0 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 55 1 (by decide)),(endpointC h 59 0 22 0 (by decide))⟩,⟨(endpointC h 59 0 31 0 (by decide)),⟨(endpointC h 59 0 55 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 19 1 (by decide)),(endpointC h 59 0 37 1 (by decide))⟩,⟨(endpointC h 59 0 55 1 (by decide)),⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 19 1 (by decide))⟩,⟨(endpointC h 61 0 22 1 (by decide)),⟨(endpointC h 61 0 37 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589))) (.fork (.fork (leaf 4342021) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171)))))) (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 21442020302851) (leaf 653673446877058981934644903940))) (.fork (.fork (leaf 4227337) (leaf 14844413698051)) (.fork (leaf 41233498071043) (.fork (leaf 42334217674757) (leaf 42334217805837))))) (.fork (.fork (.fork (leaf 25840603750407) (leaf 668530540958528860065840054278)) (.fork (leaf 4210959) (leaf 4260111))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 46732801122309)) (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229))) (.fork (.fork (leaf 48933971894293) (leaf 64327134912533)) (.fork (leaf 4342037) (.fork (leaf 17044108140551) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (.fork (leaf 688339999733990172990103502854) (leaf 31339772583959)) (.fork (leaf 48934106112023) (.fork (leaf 4210967) (leaf 31337759301653)))))) (.fork (.fork (.fork (.fork (leaf 31337759301641) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 693292363247137775041065943048) (.fork (leaf 35737953378329) (leaf 53332286906393))))) (.fork (.fork (.fork (leaf 4342041) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (leaf 51129237069845)) (.fork (leaf 703197093815532109814848192524) (.fork (leaf 4243741) (leaf 17044242358287)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 35736342749209)) (.fork (leaf 53328528793625) (leaf 53330676293663))) (.fork (.fork (leaf 53328528777241) (leaf 53330676293661)) (.fork (leaf 53330676293657) (.fork (leaf 70925010083873) (leaf 29140078338053))))) (.fork (.fork (.fork (leaf 30239724199943) (leaf 56628540203047)) (.fork (leaf 56628003266567) (leaf 34638307647527))) (.fork (.fork (leaf 32438747504683) (leaf 95111044505643)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95115071037483)))))) (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (leaf 95115071070253))) (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))))) (.fork (.fork (.fork (leaf 95115071037453) (leaf 96214717030447)) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))) (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 747749031476021552104815771662))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 35737416622125)) (.fork (leaf 62125695688749) (leaf 62126769446957))) (.fork (.fork (leaf 32439284441139) (leaf 31339772813363)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))))) (.fork (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 66528305684533) (leaf 4243765))) (.fork (.fork (leaf 65424633258007) (leaf 65425170161687)) (.fork (leaf 767577834835439090877182820374) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276902)))))) (.fork (.fork (.fork (.fork (leaf 35738356228151) (leaf 4210999)) (.fork (leaf 35737953558581) (leaf 31339772813337))) (.fork (.fork (leaf 66524279136309) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 66524279136281) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 66524279119897)) (.fork (leaf 66524816023577) (.fork (leaf 34638576115739) (leaf 32439015923739)))) (.fork (.fork (leaf 67623924949019) (leaf 35738222026797)) (.fork (leaf 33539064504365) (.fork (leaf 68723570860077) (leaf 35738221977645))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723570810925) (leaf 68723570745373))) (.fork (.fork (leaf 35738356244535) (leaf 35738356244527)) (.fork (leaf 69823350956091) (.fork (leaf 35738356211759) (leaf 35738356211743))))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 69823216607263) (.fork (leaf 70927023349823) (leaf 792339658304644127970357018656)))))) (.fork (.fork (.fork (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 46734412128261) (leaf 802244386511814691661852196868))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342085) (leaf 817101480593356630685620125706)) (.fork (leaf 4211019) (leaf 4309323))) (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)) (.fork (leaf 822053845287203943693542834188) (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116))))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117)) (.fork (leaf 4243789) (leaf 4309325))) (.fork (.fork (leaf 4342093) (leaf 62128917192781)) (.fork (leaf 831958574674831012416107118608) (.fork (leaf 4342097) (leaf 836910939368709853920291733522)))))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4211027)) (.fork (leaf 4243795) (leaf 4391251))) (.fork (.fork (leaf 64327672045589) (leaf 64327135043605)) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062539150880236142612) (leaf 841863303177095435342177665044))))) (.fork (.fork (.fork (leaf 841863304062557166928214507588) (leaf 53332555800661)) (.fork (leaf 66528305946709) (.fork (leaf 68727329235029) (leaf 4342101)))) (.fork (.fork (leaf 4391253) (leaf 52232641470487)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522758)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 53332287348821)) (.fork (leaf 66526426882133) (leaf 48934106603545))) (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 66526426882073) (.fork (leaf 66526963769429) (leaf 53332287332377))))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769369)) (.fork (leaf 52233044189211) (leaf 51133398278171))) (.fork (.fork (leaf 51133398212635) (leaf 52232909905947)) (.fork (leaf 52232909840411) (.fork (leaf 50033349713947) (leaf 67626072629275)))))) (.fork (.fork (.fork (.fork (leaf 53332555817045) (leaf 53332555817037)) (.fork (leaf 68725987057755) (leaf 53332555767885))) (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725718556749))))) (.fork (.fork (.fork (leaf 68725718491165) (leaf 53332690034775)) (.fork (leaf 69825498701915) (leaf 69825498701911))) (.fork (.fork (leaf 53332690001951) (leaf 69825498701855)) (.fork (leaf 70927023611999) (.fork (leaf 53332690051161) (leaf 53332690051153))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332555800609) (leaf 53332287299617)) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (.fork (leaf 871577492225609516479488393296) (leaf 4227425))))) (.fork (.fork (.fork (leaf 4260193) (leaf 4325729)) (.fork (leaf 4342113) (leaf 4366867))) (.fork (.fork (leaf 4391265) (leaf 124801482793059)) (.fork (leaf 124802288099427) (.fork (leaf 124802288115811) (leaf 876496006111077417330701516834)))))) (.fork (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (leaf 4358499))) (.fork (.fork (leaf 4391267) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 64328209031237))))) (.fork (.fork (.fork (leaf 61029942616163) (leaf 57731273482279)) (.fork (leaf 66528037642343) (.fork (leaf 66528037642341) (leaf 891386950410734484999132217384)))) (.fork (.fork (leaf 891386950410734484999266435112) (leaf 891386950410702958152473182248)) (.fork (leaf 891386950115555052973120356392) (.fork (leaf 70926621089897) (leaf 4276585)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358505) (leaf 67627280851043)) (.fork (leaf 67627415068771) (leaf 61030076801099))) (.fork (.fork (leaf 67627146567755) (leaf 62129722712109)) (.fork (leaf 59930564993069) (.fork (leaf 62129722662957) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 62129722466349) (leaf 68726792429613)) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (.fork (leaf 69826572574827) (leaf 62129856929839)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574767)))))) (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 70927023743087)) (.fork (leaf 62129856946281) (leaf 62129856913489))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4260209)) (.fork (leaf 4292977) (leaf 4309361))) (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 4391281) (.fork (leaf 65428794531939) (leaf 67627817787491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64329148555347) (leaf 65428660183123)) (.fork (leaf 67627683438643) (leaf 68727597867123))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))))) (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329300533) (leaf 68727329169461))) (.fork (.fork (leaf 64328208916533) (leaf 921101138278638931019851006004)) (.fork (leaf 4243829) (.fork (leaf 4276597) (leaf 69827109511283)))))) (.fork (.fork (.fork (.fork (leaf 66528440377431) (leaf 66528440377399)) (.fork (leaf 69827109511271) (leaf 69827109511255))) (.fork (.fork (leaf 69827109511223) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 69826975162423) (leaf 69826975031351))))) (.fork (.fork (.fork (leaf 70927023808631) (leaf 66528440393833)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)))) (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 4276601) (leaf 4301323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358521) (leaf 4391289)) (.fork (leaf 69827377979507) (leaf 69827377979499))) (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 137997233135739) (.fork (leaf 69827243696187) (leaf 137997233119347))))) (.fork (.fork (.fork (leaf 69827243630651) (leaf 137997233119339)) (.fork (leaf 137997233119323) (leaf 137997233119291))) (.fork (.fork (leaf 70927023841403) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 69827243728991)))))) (.fork (.fork (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243532351) (leaf 69826975227999))) (.fork (.fork (leaf 69826975227967) (leaf 69826975096895)) (.fork (leaf 69826438225983) (.fork (leaf 945862961526514563876414799934) (leaf 4211071))))) (.fork (.fork (.fork (leaf 4235779) (leaf 70927023841401)) (.fork (leaf 70927023841393) (leaf 70927023841377))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743073))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889525345) (leaf 70926889525313)) (.fork (leaf 70926889394241) (.fork (leaf 70926621089889) (leaf 70926621089857))))) (.fork (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955)))))) (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4563499) (leaf 4571523))) (.fork (.fork (leaf 81922811273347) (leaf 960700713901814876047806603268)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4538757))))) (.fork (.fork (.fork (leaf 4571525) (leaf 78624276406403)) (.fork (leaf 91818415939715) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 109412615250051) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 110512261111943) (leaf 92918464454789))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110510650499205) (leaf 110512261111941)) (.fork (leaf 110512261177481) (leaf 128106594902153))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 95117487743109))))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 96216999387271))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 131405532487823)))))) (.fork (.fork (.fork (.fork (leaf 79724190736521) (leaf 88520417992841)) (.fork (leaf 114908697059465) (leaf 114909770817677))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))))) (.fork (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 4424081) (leaf 4456849))) (.fork (.fork (leaf 4489617) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 99516339626117)) (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724))) (.fork (.fork (leaf 134704470073493) (leaf 4440469)) (.fork (leaf 4522389) (.fork (leaf 87421711769627) (leaf 102814874558491))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4489627)) (.fork (leaf 88521223397525) (leaf 103914654638235))) (.fork (.fork (leaf 121506840682651) (leaf 88521357615247)) (.fork (leaf 1030033819615609697566438064160) (.fork (leaf 1030033819615609698665949691936) (leaf 1030033819615609698666218192928)))))) (.fork (.fork (.fork (.fork (leaf 4424097) (leaf 4489633)) (.fork (leaf 4538785) (leaf 4571553))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 1044890913106887354177939357734)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101717107876007) (leaf 105015642808487)) (.fork (leaf 4407719) (leaf 4456871))) (.fork (.fork (leaf 128104447402121) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))))) (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 136904835539113) (leaf 4424105))) (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561)))))) (.fork (.fork (.fork (.fork (leaf 129204361732267) (leaf 129205167038635)) (.fork (leaf 1054795642494563965795006758954) (leaf 4489643))) (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805))))) (.fork (.fork (.fork (leaf 97318390243373) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4424109)) (.fork (leaf 4440493) (leaf 4489645))) (.fork (.fork (leaf 4555181) (leaf 4571565)) (.fork (leaf 96218744414351) (.fork (leaf 131403384938639) (leaf 96218475782191))))) (.fork (.fork (.fork (leaf 131403384938543) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4407727) (leaf 4489647)))))) (.fork (.fork (.fork (.fork (leaf 4555183) (leaf 97318524526761)) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132503030833297) (.fork (leaf 102816619602099) (leaf 133602945179827))))) (.fork (.fork (.fork (leaf 133602945163315) (leaf 101717107974323)) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 4424117) (leaf 4473269))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522421) (leaf 1084509830362486425114991837238)) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830362490931464203714614))) (.fork (.fork (leaf 1084492905179650891422031331382) (leaf 4407735)) (.fork (leaf 101717107974313) (.fork (leaf 136901614297269) (leaf 136901614297257))))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 1089462195056333739223231430712)) (.fork (leaf 4473273) (leaf 102816351084699))) (.fork (.fork (leaf 103916399665325) (leaf 139100905971885)) (.fork (leaf 139100905906333) (.fork (leaf 4596271) (leaf 124807791796355)))))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 1119166712108040132263515553860) (leaf 1119166712108022117865006071876))))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 121510330736837)) (.fork (leaf 4424133) (leaf 4587973))) (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114912858284231) (leaf 119311441666247)) (.fork (leaf 128107668906181) (leaf 119310502109321))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))))) (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)) (.fork (leaf 4424137) (leaf 4456905))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4587977) (leaf 120410416455883)))))) (.fork (.fork (.fork (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)) (.fork (leaf 114912858317003) (leaf 4489675))) (.fork (.fork (leaf 4538827) (leaf 121509793849541)) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196))))) (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4538829)))) (.fork (.fork (leaf 4587981) (leaf 131405532717255)) (.fork (leaf 131405532717199) (.fork (leaf 131405532684431) (leaf 1143928535577249675704961974350)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)) (.fork (leaf 4407759) (leaf 4489679))) (.fork (.fork (leaf 4587983) (leaf 114912858317001)) (.fork (leaf 132505178595533) (.fork (leaf 114912858316945) (leaf 132505178595529))))) (.fork (.fork (.fork (leaf 114912858284177) (leaf 132505178595473)) (.fork (leaf 132505178579145) (leaf 114912724066449))) (.fork (.fork (leaf 132505178579089) (leaf 132505178546321)) (.fork (leaf 133605092925651) (.fork (leaf 1163737994057491022556762914902) (leaf 1163730740281207899548793618518)))))) (.fork (.fork (.fork (.fork (leaf 136905775325399) (leaf 4522455)) (.fork (leaf 4587991) (leaf 119311441764553))) (.fork (.fork (leaf 136903762043093) (leaf 136903762043081)) (.fork (leaf 136903762026697) (.fork (leaf 1168690358751333830316596068440) (leaf 4538841))))) (.fork (.fork (.fork (leaf 4587993) (leaf 138003542139035)) (.fork (leaf 121510733455565) (leaf 139103053766861))) (.fork (.fork (leaf 139103053717709) (leaf 139103053652125)) (.fork (leaf 1178586625400023222798062420060) (.fork (leaf 4440541) (leaf 4563499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127008962797667) (leaf 127008828317795)) (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4588003))))) (.fork (.fork (.fork (leaf 131407277777123) (leaf 131407143526599)) (.fork (leaf 131407143526567) (leaf 127008828350631))) (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 132506789388457) (leaf 136904835899561)))))) (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (.fork (leaf 136904835670185) (leaf 1208304440598833875863278780520)) (.fork (leaf 141303956250857) (.fork (leaf 4588009) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 131407411962059) (leaf 129207851638955)) (.fork (leaf 132507057873069) (.fork (leaf 130307900154029) (leaf 132507057823917)))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 132507192090831))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507192090799) (leaf 132507192058063)) (.fork (leaf 132507192058031) (leaf 132507191861423))) (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 1223161534459014884902751813742)) (.fork (leaf 4555247) (.fork (leaf 4588015) (leaf 141303419363561))))) (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))))) (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (leaf 138005018599603))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320629)) (.fork (leaf 139104664576181) (.fork (leaf 134706483601589) (leaf 139104933028053))))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641074869)) (.fork (leaf 139104664461493) (leaf 1238015001726190974494014079092))) (.fork (.fork (leaf 141304224751861) (leaf 4424181)) (.fork (leaf 136905775538359) (.fork (leaf 136905775440055) (leaf 136905775308983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135805995245751) (leaf 135805189939383)) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (leaf 139105067229371))) (.fork (.fork (leaf 139105067229307) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 141304224719069)))))) (.fork (.fork (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4440573)) (.fork (leaf 4465183) (leaf 4432411))) (.fork (.fork (leaf 141304224751857) (leaf 1267728283084202655529647472768)) (.fork (leaf 1267728283084220674326203465856) (.fork (leaf 4424193) (leaf 4456961))))) (.fork (.fork (.fork (leaf 4489729) (leaf 4555265)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (leaf 1400875))) (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1613893))))) (.fork (.fork (.fork (leaf 1630279) (leaf 1663051)) (.fork (leaf 1679437) (leaf 1712209))) (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1876069)))))) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1941613) (leaf 1957999))) (.fork (.fork (leaf 1974385) (leaf 2007157)) (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701))))) (.fork (.fork (.fork (leaf 2105473) (leaf 117110269976631)) (.fork (leaf 138000991215671) (leaf 9663807499))) (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 11678081070) (leaf 12080734260))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214951990) (leaf 12885426187)) (.fork (leaf 12886040640) (leaf 13422911560))) (.fork (.fork (leaf 13825564750) (leaf 9866182672)) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496))))) (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (leaf 105562780467216))) (.fork (.fork (leaf 9664225296) (leaf 109960827043856)) (.fork (leaf 112159850332176) (.fork (leaf 113259361976336) (leaf 116557896908816)))))) (.fork (.fork (.fork (.fork (leaf 117657408552976) (leaf 131951059927056)) (.fork (leaf 136349106503696) (leaf 138548129792016))) (.fork (.fork (leaf 10201751576) (leaf 11678146606)) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 12886106176))))) (.fork (.fork (.fork (leaf 13422977096) (leaf 13825630286)) (.fork (leaf 16107331696) (.fork (leaf 16644202616) (leaf 16912638076)))) (.fork (.fork (leaf 10939990040) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 105563317338136)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 112160387203096) (leaf 113259898847256))) (.fork (.fork (leaf 116558433779736) (leaf 117657945423896)) (.fork (leaf 131951596797976) (.fork (leaf 136349643374616) (leaf 138548666662936))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12885426211)) (.fork (leaf 12886237248) (leaf 13423108168))) (.fork (.fork (leaf 13825761358) (leaf 16644333688)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 105564793733166)))))) (.fork (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (.fork (leaf 131953073193006) (leaf 136351119769646))))) (.fork (.fork (.fork (leaf 138550143057966) (leaf 100067638165556)) (.fork (leaf 105565196386356) (leaf 12080144436))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 131953475846196))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 105565330604086) (leaf 12214362166))) (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 116560447045686))))) (.fork (.fork (.fork (leaf 117659958689846) (leaf 131953610063926)) (.fork (leaf 136351656640566) (leaf 138550679928886))) (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 109964048269376) (.fork (leaf 112163071557696) (leaf 113262583201856)))))) (.fork (.fork (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 131954281152576) (leaf 136352327729216))) (.fork (.fork (leaf 138551351017536) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502))))) (.fork (.fork (.fork (leaf 14227767363) (leaf 14362001475)) (.fork (leaf 16107044931) (.fork (leaf 16643981379) (leaf 112163608428616)))) (.fork (.fork (leaf 113263120072776) (leaf 116561655005256)) (.fork (leaf 117661166649416) (.fork (leaf 131954818023496) (leaf 136352864600136)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138551887888456) (leaf 113263388508236)) (.fork (leaf 131955086458956) (leaf 136353133035596))) (.fork (.fork (leaf 138552156323916) (leaf 116562057658446)) (.fork (leaf 131955220676686) (.fork (leaf 136353267253326) (leaf 138552290541646))))) (.fork (.fork (.fork (leaf 136355548954736) (leaf 138554572243056)) (.fork (leaf 138555109113976) (leaf 2629643))) (.fork (.fork (leaf 2629771) (leaf 2891787)) (.fork (leaf 3022859) (.fork (leaf 3285131) (leaf 3481739)))))) (.fork (.fork (.fork (.fork (leaf 3514507) (leaf 3530891)) (.fork (leaf 3580043) (leaf 3743883))) (.fork (.fork (leaf 3776523) (leaf 3776651)) (.fork (leaf 4071563) (.fork (leaf 4137099) (leaf 18858770448))))) (.fork (.fork (.fork (leaf 20335165456) (leaf 20737818640)) (.fork (leaf 21543125008) (leaf 23690608656))) (.fork (.fork (leaf 24764350480) (leaf 25301221392)) (.fork (leaf 25569656848) (.fork (leaf 25703874576) (leaf 28522446864))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28925100048) (leaf 29327753232)) (.fork (leaf 29461970960) (leaf 30669930512))) (.fork (.fork (leaf 30938365968) (leaf 33354285072)) (.fork (leaf 33891155984) (.fork (leaf 2302099) (leaf 2629779))))) (.fork (.fork (.fork (leaf 3088531) (leaf 3481747)) (.fork (leaf 3530899) (leaf 3580051))) (.fork (.fork (leaf 3596435) (leaf 4071571)) (.fork (leaf 20335231000) (.fork (leaf 21543190552) (leaf 22348496920)))))) (.fork (.fork (.fork (.fork (leaf 23690674200) (leaf 24764416024)) (.fork (leaf 25301286936) (leaf 25569722392))) (.fork (.fork (leaf 26911899672) (leaf 28522512408)) (.fork (leaf 28925165592) (.fork (leaf 30669996056) (leaf 30938431512))))) (.fork (.fork (.fork (leaf 31072649240) (leaf 33354350616)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 2891811)))) (.fork (.fork (leaf 3285155) (leaf 3481635)) (.fork (leaf 3481763) (.fork (leaf 3514531) (leaf 3530915))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3580067) (leaf 3743907)) (.fork (leaf 3776547) (leaf 3776675))) (.fork (.fork (leaf 4071587) (leaf 4137123)) (.fork (leaf 18859016238) (.fork (leaf 20738064430) (leaf 21543370798))))) (.fork (.fork (.fork (leaf 23690854446) (leaf 24764596270)) (.fork (leaf 25301467182) (leaf 25569902638))) (.fork (.fork (leaf 26912079918) (leaf 28522692654)) (.fork (leaf 28791128110) (.fork (leaf 29327999022) (leaf 30670176302)))))) (.fork (.fork (.fork (.fork (leaf 30938611758) (leaf 31072829486)) (.fork (leaf 33354530862) (leaf 33891401774))) (.fork (.fork (leaf 20335460404) (leaf 21543419956)) (.fork (leaf 23690903604) (.fork (leaf 24764645428) (leaf 26912129076))))) (.fork (.fork (.fork (leaf 28522741812) (leaf 28925394996)) (.fork (leaf 30670225460) (leaf 30938660916))) (.fork (.fork (leaf 33354580020) (leaf 21543436342)) (.fork (leaf 23690919990) (.fork (leaf 24764661814) (leaf 25301532726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25569968182) (leaf 26912145462)) (.fork (leaf 28522758198) (leaf 28925411382))) (.fork (.fork (leaf 30670241846) (leaf 30938677302)) (.fork (leaf 33354596406) (.fork (leaf 18859163712) (leaf 20335558720))))) (.fork (.fork (.fork (leaf 20738211904) (leaf 20872429632)) (.fork (leaf 21543518272) (leaf 22885695552))) (.fork (.fork (leaf 23691001920) (leaf 24764743744)) (.fork (leaf 25301614656) (.fork (leaf 25570050112) (leaf 25704267840)))))) (.fork (.fork (.fork (.fork (leaf 26912227392) (leaf 28522840128)) (.fork (leaf 28791275584) (leaf 28925493312))) (.fork (.fork (leaf 29328146496) (leaf 30670323776)) (.fork (leaf 30938759232) (.fork (leaf 31072976960) (leaf 33354678336))))) (.fork (.fork (.fork (leaf 34159984704) (leaf 2629699)) (.fork (leaf 2629827) (.fork (leaf 2728003) (leaf 2793539)))) (.fork (.fork (leaf 2809923) (leaf 2891843)) (.fork (leaf 3022915) (.fork (leaf 3088451) (leaf 3285059)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3285187) (leaf 3481667)) (.fork (leaf 3481795) (leaf 3530819))) (.fork (.fork (leaf 3530947) (leaf 3580099)) (.fork (leaf 3743811) (.fork (leaf 3743939) (leaf 3776579))))) (.fork (.fork (.fork (leaf 3776707) (leaf 4071491)) (.fork (leaf 4071619) (leaf 4137155))) (.fork (.fork (leaf 20335624264) (leaf 21543583816)) (.fork (leaf 23691067464) (.fork (leaf 24764809288) (leaf 25301680200)))))) (.fork (.fork (.fork (.fork (leaf 26912292936) (leaf 28522905672)) (.fork (leaf 28925558856) (leaf 29328212040))) (.fork (.fork (leaf 29462429768) (leaf 30938824776)) (.fork (leaf 33354743880) (.fork (leaf 33891614792) (leaf 20335657036))))) (.fork (.fork (.fork (leaf 21543616588) (leaf 24764842060)) (.fork (leaf 25301712972) (leaf 28522938444))) (.fork (.fork (leaf 28925591628) (leaf 33354776652)) (.fork (leaf 20335673422) (.fork (leaf 21543632974) (leaf 24764858446))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25301729358) (leaf 25570164814)) (.fork (leaf 26912342094) (leaf 28522954830))) (.fork (.fork (leaf 28791390286) (leaf 30938873934)) (.fork (leaf 33354793038) (.fork (leaf 21543682132) (leaf 28523003988))))) (.fork (.fork (.fork (leaf 30938923092) (leaf 33354842196)) (.fork (leaf 21543698518) (leaf 23691182166))) (.fork (.fork (leaf 26912407638) (leaf 28523020374)) (.fork (leaf 30938939478) (.fork (leaf 33354858582) (leaf 21543911536)))))) (.fork (.fork (.fork (.fork (leaf 26912620656) (leaf 28523233392)) (.fork (leaf 28925886576) (leaf 30939152496))) (.fork (.fork (leaf 33355071600) (leaf 20336017528)) (.fork (leaf 21543977080) (.fork (leaf 24765202552) (leaf 26912686200))))) (.fork (.fork (.fork (leaf 28523298936) (leaf 30939218040)) (.fork (leaf 33355137144) (.fork (leaf 21544009852) (leaf 24765235324)))) (.fork (.fork (leaf 25302106236) (leaf 28523331708)) (.fork (leaf 28925984892) (.fork (leaf 30939250812) (leaf 33355169916))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [35420883269812655394817,43893531317140859200334999466348548,29856974738307892275596510602104838,244597423605448176702958263867608043536,1644360053834124907879560590187592116539414,3644649027684030516660369002521,43974660955555465882030788471492635,204715715923834479875035254791665913886,252573765106094788093570493781053444128,22717804197570936019325552790081570,42512821916204311943080085215842343,252573765106100831984798803976665862186,206045106109574001498458168018311352363,3763488851832612090560235606065,2341300876828104719811335405163223560130610,4536095224758256227553485590579,32886730854116157514563312765433374896712696565815,25151990491887668129870123727786042,334986226631124635566015799560618381372,1644360053834124851059899494347431228936255,22717804196366732980586534314741828,13738239170499473369203402596375472641592135751,233962301535226727747133575536386150474,140940972107,145237708876,3644650234838908657026756776015,36602664120129122504788,281815159004971260743622292214492958807,299841940201797530973638744,3644650234838908665822849798233,147387617371,1393964739126586348821742998580177390014559,233962301564954217193286210091148644448,42269670743487100654289191162679394,146314006631,139865002088,149533528169,29856826167367962444069992996016235,3347527697054309484932488564845,281811264772426257750606996552715341937,139864215666,142013272179,25963385923326578785330459764068469,3644632100508856551023087980662,15578396065443909484708332898619512,3288099320137791868688260272249,3288099321908733349556975439995,30506011848043778176203174583111805,3268289863133344097525284802686,26854801702185222375792807223038080,304677643984648196863725698,232140323415797669238149252,15578722910638240376722925103616135,28337441763843861024905,10397551317006367000822953176407099044461141174114772586637,233962301564917945434128989302559871118,34388352219162156208272,303083537579696611855188474320744878225,249914984615784383621548223609961156755,249914984615784381850534671952799076501,212692057929625910616795628322530791575,212692057483959033993285395959386706082,1677031139817766893050037790876274155720883,249914984595977343288003923809345999031,212692057335377215059369014069516308665,265862476112590165051119559366939250877,265862232723678548598829126245079847103,25963385847162776283964542435725546,34401264525765547754731697400451364,186104252075671479867369263687937560884,43162096766047774152942870219264309,24989711368122979023220606944547127,186104251986539797038821883895201075512,2308641084901010426155525582032168899842361,751328401830199965595201289394025873053751355124289858,34887626399937359663897861271523651,244597423605431251298635693903765213508,43242750948432238402841872903016774,144701559177,29858083935000943687662457752916379,285803329997958015855437189731939979677,30830530399284353119650688324735390,34400789148326948323602013210513823,281816538773338266188432059822844940704,349206944715381676019619315490064165050027302534428152107620475655516576027043,3723878398533908730527130325414,265862476172014914599720371986606068135,29856945013239396743135804331037096,1742373338559485594938544453723869359903149,212692057454219458830693445273608262063,66172145064436149133945141180212227585671969340056027259209353628597296352428148692047905760901337521,138792767922,244597423605431250413191978365706736052,265862395022569459364472591800288678325,32454242362093741088905258800255416,2341300877963929563555027474510490168103353,212692057483959033993321420358359093691,212692057483959038715741961816694886844,986041800147833662238229553696423106035015674301948309520760339743742973328731937589766394302,4912455596463784758257670164928,212692057414605377573507233281307840961,37321971159045143031472553543995843,108428244390514078506492433808266131764030822617851534335295650134740295142914624445747653,2341300881777161219535163002771723456516550,27586176758401615272575240493470152,149533594057,244597424051106590845695162835050861003,34887794776707811614253449079099853,244597423595537402833829644264231375310,212692057483959033993159279775851745743,4952060006904763897976056320464,40242806545342526425218438690804177,281815158995077412869076037362729095634,5836437508030570983381013096816103204167222747559378031070,253903155380969617994779996591278756319,42594189297145527381072347183256033,281815565128544398711162796566763540963,35374632025900666463176820036080101,2177945404801393765991652593900755492540905,44615746455972551475010088732260327532998775113066030282479922404552872426,167495060372394956534324562021480927725,4912455596463820795857493037550,329669314529129430118844100839923421680,8965841583733046445585377934158041169611461111,10348640242513888695765120031128780664122118648,29856974723800339286011030179058169,503897938930858780843296178275108166947755172673682343129083341791088022655482,329669314529127012267078770800868200955,2387034936694494037037598642687]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 4172331964170370916729269231503718835024273834218842686658785893330014701358984651811306450371886903027282304247588817917750784366641372029639767748575646017277288874394757742506448429885434312180280973486697767281095819766465820796598328437831206757831910989650752806583565422016323040773588943092003135473801919620990831072416630906475137665730288500479638278379354177594339707765984546071409438868717203029976681838828970850928483788402333863271978165226949274680292835024736734936873231305244925049185359635220248433987860998179238958657850007369128744890229178303293505844694567864108828212231018245400263290910436186878386163838133651370960304313564872790040158226323427204517605527728647072710493893450673988048011470803446501082902156852112990831109814305017220955595334595637347354762408635529704780828619124974744332132313524403968546695196000605184502427931854704065783655024662528501854559544811412718190204719828106927913767762494705161029445328963728587456791218858297343232538692068737901955434017934718934468151209531459360311266452256918326588602112513285392842953400609609385757840809087542192131164321408272147505348667194879014387214491535612928357907296384709165730851129985362746469266531343079703834334969164100445479037607660249353107684602468735154535386401209111514788963359605353773770136490297171265861387086671529521995560865751480433962809689064591281750792500951614559643841095945600736443471667973443845467152035516652698257214613957306230156404446383376491959581195759832226905554723479489306623993528112109149289330668516715827760712352016227994659919209986495555692475796747856095179247675648538158610761823961503870126248208612768113413849738187889694578818385856415800566713855222377848913676140680495546089578158405035066578576865804547527016177149206370949871390069190482790027897620758164179032181060668201013893590362223080320029401315917981093779447513094803451589371718935984406145424108307947271429387110785407182530364385450258260928872861072404245209762406165994456866684238822602717625966662193562337825134277730362196894627063284259332207246133308469151660195255296719993025859109514288746744232872657577462423091376030310662909505635195800193933589973579154384661322094679413006812562718781480977585936843566886990951887560832362744332495005590191617587812413862356622065647476968700086026001101193389801057124575494510028600140246986249304694896025194972673399287420178787500329761523900290210267150835746496222173048699642385800069798714829814014399617440445057043380457868171476610831988997032573235644004970942560684346485293777891352807179919439477321966154429271854658535120905723776319780870640185866057391099994948106781407517224455339917389108660320706505788597542699911197397171016905765013014308772343405340606481702858882801750902723420743620676550300961972849452855094374017493322820219090289786834338280218035090257426772105676394406249427428851761465480161817251232101062087906812539331134165610887897928874912957508722073102296967179733614577828377208794500368824286045624633376718985136713848499890282197812723267958669712245886890294166488975783538016336126511592956969640295470367842379746691121420569796929969798709982971529990595117076984833500683107956092589068275232229050862429559715562642047189669473933600052142814462179434205703991537047558087319772660647586858264530968951938192769430715169053651666305467459808359259909530845725766383100866159795243804335004950588240062087408882270576078354314713608971218587081306756092848532524442324622)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [44542568424457712653901311507501569,40242836246231324181125711494943239,212692057454248473050364196373801210377,754345309350739293193389031061363385264296152827171363,41945152189828673927506035142103610,4642603440866202925454913712040999609856753823012079276159213790271736650791606221090185806921730747504529985,4555904682500627811459051950658,30830530399281991810323858977591877,40242687689799242288995239051301451,30506011848044368562085525836173900,19310914114291507199118939268059727,34400779250852148744550678072136273,496660933353526518629322991712065172706925798632079807876617242790593452053078,1376997623410690678515672364753467167166164705389056603,30506011848043777671793419247850076,4476666848432088471460024291933,2674044785497858175912212894303,904031575804392245143645056591249485087655456158093921,32453915510860388548708139377627772,24502874146735860711267074377716349,937133041479089355325851464640464247179720990941225995589856327025241352496314674992191640193,265862475865002157194043504385235358344,212692057483959033993285395959118205577,289791419692923541869961864077247124107,30506011848043778158188776342065815,32453915510862602248077768600621720,10544838503802665154547823053070619421558557720623975764637,212692057483966287548185071534948651679,42837340469862738669863241236419235,43486615319706200879726026239840933,44461359499843887198057040104985257,45434994447018386152554990564086442,138791064235,138791326380,138792374957,138790015662,138790277807,138791981744,138792243889,138793685682,41944676733798531495709248820712115,41944914447302065171209562179834548,139867361973,139865789110,139865985719,139867099832,42269195287456958222492404841288377,145237447354,145237971643,145238758076,489423927776194256415349805149022178466096424590477272624151143790098881450685,146310599359,146312434369,146312958658,44218049870799285927118155486925507,140940448452,142014452422,143087669959,143085310664,143087145673,143085179595,143086752460,143087014605,143087276750,43242988661935772078342186262139599,144160363216,147385389777,147384996562,147386045139,147385520853,148458738390,148459786967,500279436142192649736309584993586669827340485652881075502850292290840737354456,149531693785,149532218074,149534053083,149533659869,150605435614,150606222047,150605959904,507516441719524911950282771556629664068169859694483610755316391291335307956963,43243404621879115461828206064210660,42270086674409139736314939791774437,44217594224227918884573400583508710,44542112777886345611356556604084967,45191149885203199064922868645237480,45515668438861625791706024665813737,43812342201985809133755960339600106,44461379309302662587322272380752619,19148456740462739700920832449975020,45110416416619516040888584421905133,19148456740462739700920826275926766,44217990394058842542234905365320431,45516064608692549449367529447625456,156864157617871972998593020418441286385,156864482255270293048355539223127790322,156865618070208097541899280269200265971,37192095212952838640372,40242836246231619887554211526120181,26936753373896771997326899487871734,37159692081219635016118158491751159,4912451970867007620265117258488,29857420399139886651724736125899513,26936753373896771997313700248064762,4555910727129671834804542804731,30830500683885788332523516058833660,30830500677841897104213320446415613,3723878398533908730527935632126,3723878398533872701730916668159,3723878398533908756916214698752,5070913132336810622118589895425,5070913132336882697304813867778,3723869935610413541557664486147,3763492480381300689683561190148,3723878398533908756920510714629,2614616411532981747643557483270,3644650234838872628229737812743,3327718237245794467389037351688,4912455596463784758257938600713,29856974740725743914825768683082506,4674761435005335321266384278283,2753282622960706511864854680332,2733473164185317259833700913933,4991683760158784831759117456142,4991683760158820860556136420111,4357848780225334956892925727504,3347527697054273456135469601554,5031297842006212819711761978131,4991675297235325671585865274132,4991683760158820886948710454037,4991683760158820886948711502614,3565412399737351657696087249687,215350837716757361801984392577199215384,3565402728330794740662689600281,3288099321908733349558586053402,3288099321908679299764377228059,4555904681762703998716461060892,4555904683533645479585176228637,3565412400770423369019350586142,4912455596463820795851050586911,4912437462133768681051288769312,4892646137688395506226247963425,4120135278462438790265752261410,4120135278462438794664872776483,4833217762395335503453115126564,280485769175771770241790212776003834661,4892646137836059539611007259430,4714346501600092891192249684775,3565412400770423373417397097256,3684259480983130226464554357545,4120135278462438794663798772522,3644650234838908665829293298475,3644650234838908665829292249900,4555904683533591429792578016045,4555904683533645479586786841390,4476666848432160529054062220079,28559851264043388645279596993844016,29856826167367962444069992995918641,28559851265248772635984480359682866,3644649025913053013600563106611,281816538773338265745710202053815702324,29856974723800339592255804840252213,29856974723799454148540266781774646,25963385914868820504593912849797943,1094463083951787896189621329853276509967160,265862394982951749853871815225852302137,29856964829951874714095794441851706,127618220558289149248935119683593179963,40242836246231324739633639013782332,34401264525766285732600836907078461,1312262408297816423598194070803927000159038,40891873368057206489992163032306495,28559851261624356414445016544875328,30506001937269170889557269914817345,30507200268063640538086415674381122,30506001937267399876005612752737091,29856964829951874786206165306413892,113403480280133594345256358242879610002793126646724923708286239534948788812191307575857989,952905619312796346097323524489676770775878,1269232338501753784280145374108639786889889920920589127,1287202962678927056298359362745851655836206944544625480,30506011848043777960030392737829709,30506011848043777960030395153748814,22971600283351589899423062643338413963257684989746695652742744170723545983,35374939035030261663501614721930126,232515419894156671640582449363578719167770754391544511782252919606363638207377,99640556391156838397381847441154561105799385898710834199663507,1904766319772931454079651425186436867422378031275512127251465682054625499611141020,8578345653048706666858048600771623581267914969035445684463839064071219887399989799414990490833861,26936753373896771997313703469290439,8578345653048706666858048600771623581267914969035445684463839064071219887399399413517246074983404,190472173881703834645323506827426562756768609740772916234484523768480468774606881391402104110681497106417444968001735293915419579956251765893704233656263138297266180877619875353599]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2721712907332871163318914453334636718424280500832145441578656013049465566044482820123796917116287150193421574902252391672179519336194608851769719643336980018116308708256299178402565368740964115277846884492786765614373126073391390828668316787154334721948963423437495699258570142567729047597071886699475488193533387098334351732426779833253159210517689273236463845161153482559080701940799560320019110581507095878283796204910903897866631952509807773618865734990846196111731687349462162187664520928608276132185083892794401384764346754708089710154650416408936742814228730915862330211825177983768015433699162106618924742145562611749472232529881023003838421326488859710503925373450769355095818035616463888454268775080254190331288382759705142043505259857823360496551995677658246447285783317243596282412563322266168956600118775677264500997937388504718518912768541169600486099955120433078860674232859001501809124329701102003432617506846187881807755857573996505620543794988376699523068613764422903286587291498728127897515221997805214072408165681142595838616622156186097696055753104619961449858537674501311019892027187780721322321141542679496823145536896359106881002637485796316279035167218372402645552580050780866968711513896062931609438761853818403623333697629347083398656784626498974804893352767456141361116726754237652151958123328025796888107047819900118462155392025101990644205098673299919331680716131277004889787146363608843099032450357205113379388213338108986768346232639055741696556051984202445088359143252132104113572047157691639921876541360268351446420078236229085470840827652872768306290004210069841332177880465067920798498389601677073819931915861578206949775215308061545416918029574150533560225931203833588739033569195826851232058624801812726953244064517442566733802650379997526079770998762351670773689278768864009685136721468773151711910414082203800572592265775487576785997618722166043470326236744143906584076123030185995357164164753723919161938035134637611383242789466851483929409660747444026545052280470910161672337545353286365709756507049364182872923646377841491421500365252794337801158699122265415188323861594614849022859560328805183221929707309593832178218613884340907641060123908658245549035214123036360188543686715459416388367962662866870153995301147013075131679047412989936749873340284013813486345260236275652626807810482565510595670341287223994193648412406810005036962310639377268971234639604672690174229881963716005545513754700711003456775975153835113245211331653014815671110407084230918642008650703607159346054377500057686267417677025531544219714830177510435435411333897555561137557703568867077502106672311632661799336469778083615693718734417550389652486068774859849918469034973889060254834761001989806030118210268531007563020078367277164376338826145028515547677974668822003685558423708186361637121067605123590383834442477126313707569279859933443773387381785032553838502279038549062269699686366179171341503648525229745496314548096568584905308294143087837731700893608328719628287129997620733155790151685961124114111558005098935818980916105779395502188244200970662388534877183908268654176869724279825294433220529401793522174621540136098136260781957785591790692386165596333337308513196611113200187856405497632299434350270304496867608555844953557251134901298688670793480882439301315614910567445475087533705543845080483832451736456261478874938101996129078174713014776451665159709715712036259761745686982398018411045747903007191735564973027461736976611052654004928398366642200090839902667326613591405024907763063305854361058054129268488150806905552471782994344758127111865586190377976598782666746960452793326447910234153851976786414607926987793563330077133685508529616494983260540006)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [22198604695802055869872782070716508106015167748174383834844891342321489008,281815240302981611722361493741374805124,30506011848043778176203183173145733,303082807254490927556011996220332708998,12163153856342387330883731875086823016473211476660699272333,1484759985137642026444994002446335716239624950720500881,181245115373247317113187939999496747845973966066837,2341300877963929563555027906908830953804950,265862394982955378107340423002442962071,281815158995077412869040008558193939632,21204537537353559921467440655146417592044345520993687619302420940864361662,1094464413504470603071743788869746185475269,285803330275256584802972368094839117000,10544766670267242386942714080437423178983288814222006817993,30830976061325863755319075576911053,489424700798776309015874423134403053764021866452592120397720178763997081244879,4009360816342610315084637348763216750088340724760172692346025485848549412592686288,2204283805531939011803693368963188620228029750913957279514660395970588035166992517090039567571,265862395022569459364706811967606887638,30506011840787713996911619969029335,303082807244587407241764982834264806617,303081428020921273522829946884962129114,2814898823222011153470953464510555282019547,372203474579307724337596985681841820893,10616287311809095625144310778086313423119586527,244591987919657472651178308204752180448,1742373338559495534726633325204943794083043,212692057483963869696599885472127685860,212692057483963877960795271490243564781,15239595305951196518916531540833573605523849094583666494136693018203447617257413809409,32453915510860388548481635418674434,4068652698633081415514911618641478025567957243413750881120227407689775147609756931,4157581023167340253600214135128150338799268591636962834302530832207852431173227781,233962301564954217193286221088143971591,253903155390880393487528392235268412680,212692057483963869696491781488079017227,10544838510015920506478571170457858477467634376103020467471,265862394982955378107502585576793052432,30830530399283615249887734573470996,112904457075043384726536569325657028545180888961021403106235498867635494196688774429676834,114396123227427899820050227617244170798305785027005126414777383670073407287147787473917224,233962301564954213651349218352329397553,113402569594802099636873148443965140412028006685507353136158852344781211253829747052385595,13437824921465778765286005850674622283551917619992553002308,10397647102363246619095309362089103451854060019668115526999,10544838505996790878585371873455051089480949450164382471514,507516441719524911950282771556629976300384033676137116206710442761680258078044,2068999877609126981555367684919829447742813,18324621684711579255554640385756547424146560761019384766345704272457980246098361571591149064820066,200727544564406592507241439458740344164,40891873368057206489985562741314917,233962301564917944548541147580503954790,26286993318060046824709804441834855,204715715834672574343773432228915320168,265862475865002155865607695309296113001,265862475865002153651944363268621473130,1355812570711271175772848061488188799849839,36997412994932088985341109347816819,32453885830526723783090145503745397,281816538684205374434173162794622653816,34238985495089327422093531833013625,4120135278462438794663795004816,500279436142192649736309584993586982059554659634534580954244343761185687475602,30830530399282434370021246505751962,303084186616800300898129499820508059035,372204042546194121397460360335843202461,212692057483891333409445156183183168926,233962301564917945138891016524679583136,32453905642403350847595833979311521,233962301564954217783582020451196474789,4991680133381362016668612302247,265862476172013705378482625205320029608,1742373338559495459771904325492637179057577,37322139518890485843187749662102955,1045467074033716445351664372700960034395564,281815159173344405303593612030386640301,303082807254484882779267842521732224431,30830500677841897104213318567368112,253903155390880393044860577660962051505,253903155390880392306648525745857992115,303082807254493345407687254275701085620,303082807254493345407579024947864147381,265862395022569459364706778952189351374,37321971167507623768772758745552335,285803329839493228493781202322612229620,3644784427818549221708359276021,4068652698633081415514911618641478025255741362793381432661022255619461527533786614,5885357625970322218507723593295607549778971876487013602808,18324621684711579255560068692079254364052143645722135994150246886298767458513118891389919015998969,33330447371364470085317198631169231321609544406616726939893499544371789996299861366266,4960946158384902923828378014166080189959210744205224699619119005701631]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 35937464755302701341927622223900753838717547992210406643344270188490507085783196119171374966981823899979400836369624372798180271294987868702749614450998293744110342855121493752038369145443463930812349225666178580519131203061458697475181527504734723777675099066909177601090648138836572722886930525748944196200160199552699285622263514303382265373398140123556670055578956312985391840084256414923543213418438620004121474041664292826715222432609593114381199018406917162138459435738306283018393595445647623392185823366763116695718699025115906040691407851910351668374187673977993495205142994294309797227739633250434873282917892805875143255065650512536447362949137428961431078756755247782847185764960554411187235412745506356625055395276300445096479451117039945774515482038311112603607396313164210265095419025763098243559858659039836146799491310596406161738766597234519391980737919905712370972444931434060246953713946449722960813188890540997226420890785952121517996964256686264464143464774578554855928066136521174387256766839243612571736067768014192628157282691407941018272759650669662378567140909134976677105796183368651371849221014501448205285037818763936823308840504283898046106031897274806605896965900167026300410909542660685475400757617556190935507679261622845557251416751975046523877621378349966394410416220183518776123051999748906821590118618243504957599552691018980124792198077767191431582843305882364608537392826555136869063167324068008667207758114303129825440771358729034052832032506326601625311788480223678493725159426616743452494154898422839460258969338297078094337445490081528377387840063908954932858779976096461514791001292482836870742928180658306144226365374241883109750605164659139757918261579916986075931309220048850428291827239331440693181706602803392431862109449827300353262796706884461333483653304302675807286679844165914620262251075376882203427610426851824967540486677344532159456427547127554787290158794784022287222342180331534662571892387710807611633533454907629990856704944496351644446362386112036865211212314072144684129855745045201996020988877619569476702379547219525638124886696331482555701600779461083739802276627998825127436686999852547363391150878564258419425465383395989232039446282066864124794198612248509696210067524701614200923702536071767550826474216061270122852852369527519513226750984680005618137060064508813654948833784925209899932228181858139090837028789856458379794918279610200121018028977342714578905488106944331008926229496238627282420128324327555849085448985645464744621984061113680238611985887950324766114247980327605557934896845209963800853286124363069222456662289088866934396177713933050332998984795610358742319201232901018792951699211107572001772610422152073069064982649050521859075766450577472303386534650786969614245462376041217375119818406142599775898258755841259458844382485970703477081193931512298879560240141276303988518433145125823048814554304288101160652224396288532773717173979094104117455855858226144530958921411073987369645482376756707404935516369900170326019121808027025059628125074520432328781094142432268996304129621542913190647975671709027878229348351183613748959717878257131408512445969827974495101419137959457763994925230572376300545058679194075958546219407545428962948572587294355108853740026678896756008)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [29856905399157254167244872430818821,1742373338559495527473078389485178050319878,303082807244587407241764982818158679623,233962301564946960096377471987784619607,45191318289781158529746954191279705,8077654426810992548909315425515311513436770359532498670007623400327346380039753267511290380162651,4555925234239507208155616024157,36997412993724048717548217946084967,303082807244587407094082820692123063914,1742373338559495534734897628679552258545259,34401432955729326045929113350575725,337644682622688423272516633379289798254,4912455596463820727671933408881,30830530399283615051696364278158964,30830520495764334128664042811561591,40891843652659379770786331343197868,40242806545342526317200218160273071,40242806545342526317202417183528625,3723877189607836898926196954803,1860289496279951512708231651732307233888829296104166719231543541397901385952401077,888250643370625940038485103375567127561923170018419581595991287615259937491175617800929023671,156864157617870762744337563727712851640,19148842992262549350840910433326778,52093929536524157818558,489446786360094826762613789060438039974394942663393100944421842070328104720063,2337505251030925999026462627522,28559851264039846780347651235780292,343615741612568149783125404800753407686,3971604240612295381216374363852,337644682622696886934710375181049501390,212692056859965925798992848436161451730,285803329829580036330057194135986018004,303083537579696609788990885333387450069,269415772397458143863466829732639541073837354066745047,40891873363220765341772897511544536,2236876381153564986661437390435388605715322492399744139574864177418535620145645700182039860956,2236876381153342665850101743340175349424111800485134114607509818709953070711546064016104756958,204715715923878005484186006542571312863,1742373334908651895295463520217660850083554,200727545634048443732645679314963470052,265862394982954168886535065768265520869,303083537579696611560004540344373090022,212692057483966287548203066141443102440,40242687689799242252957645939316458,76562153366487664990375002563858971349117361427540766837037177576452564969323988985962609791971104493,35374384433056663080426609337603826,10794834846150292915268020629002363708123715315,34400957516636542958292661924271862,44045678565548080301432626279370430953549976798049259735620389074751814740823735870227292780939046390469100799871535909279483,76562153366487664990375002563858971349117361427540767202412586909178294520245197165069393502973204220,3723877189608053087101741963006,372203474579310141894088338353777874688,29856974738307892383735682780534530,30830530399283615249872344632399619,3723869935610413561348873787145,329669314529122173022133540928552867594,29856964829951874786206165037913867,1287202962679106736687261877917840783126101621098419980,37322139546697403061859105378801422,244591987919657472651088141645614847759,134472424156832547780891244640526476868786043492112,281816538377193826839723596556755277588,3723878398533908730527935534870,30506011848043778176200975827375895,206045106139284562441307294615890335513,206045106198746787804854419809362548507,76562153366487664990375002563858971349117361427540767202412586908513680522352739228581461175814067998,37321961263987309521768161523144480,265862232476086909831791068532863112995,76562153366487664990375002563858971349117361427540767202412586901867134816001878949421773241587078948,30506011848044368562078928765490982,34401264526974473574346300805322535,281815159173344405303521543444453660456,212692057474045842272445419133804222249,29856974740725743986942745207379754,627197160378266951601152021003132693291969424814413964925452558340051082072076077984529779363941810968367,85508105368150102447628187303475393256966192437041,289791906767859638938543304787067803443,29856964829951874786153388748281652,212692057474045842272445438925550819125,1742373338559495534726633325187351608039222,1742373338559485614281357567540343969158967,22124680539817591831485038769703506774580434744,206045106109574001941288112178397484857,4555904683533627465186666747707,303082807254493345260005092149665470268,1742373338559485623952764232563559633000253,37322020685109933053746711951349569,30830520495764333570149508827223874,1742373338559426193159471977393331077388099,69180182231459065160973552689321217885194788756120440360627841417820602887164079880805951566189696836,281816538684202956582497904731738085189,265862476172014913714006429475520649031,34401432877147376757435356195067722,233962301564917944991317048532981880652,220660610242190476886619678899851106125,5891064318401600026685809818365184096416749697373880153238452784600912,709251034960955576946853560945139885749077519268571030055933187924,709251034960955576946853620838159533823709378504761455697839265625,87771813331000602317092947252300627643631137461035841665378117312290346790217874354145923582184920926,281816538674303064078745417750848739168,46934490588974176551847973630969065375637110847408663775701949085974533986,244588337076025294740818795960720693091,212692057483891332376283350872844179301,29856964820279730161315023364265831,233962301555033768375591571344690517864,29856964820279139865504664390113129,627197160378266951601152021003132693291969424814413964924721807521378984310736034159593755431632479197035,76562153366487664990375002563858971349117361427540766837349420686973853494822936615801529683531011948,627197160378266951601152021003132693291969424815002470151908926597300540179231598914628643567964778927982,233962301564954213651421278132237014897,2308629782568754283408842757536114598483826,204715715834672573900997489475398571891,29857420400348812579478538015905652,30506011848043777960030392468412277,29858074087093430806254038289913718,40891804034951787901631408023181175,40891873363218994166102640828258168,2177945402286097666895687446139895498151801,10397647096151864660438971959723442910596193854089727580027,30506011848043777960050183677712252,30506011845625926320820924791428990,3723877189607710771739761481599,4912455596463820795849171539841,1916619174420104949668499079423309298800514,30505942510102213065038216379012997,204715715923878001794837172006498736006,181245115454917081531403911285460973971637613631368,253903155390880393487528398838243989386,252563623901301424001135972225541379981,28559851264043978941089957041674126,2308629781919647840565619933301245562066831,154929522061197964722051639129158319831460158379920,34887487749443295939750941810956181,227315350190566762419493051415436924823,4912455596463658604682418624408,233962301564917944991317063940371912602,40242687687381390667784777257949083,10544838505994917615988695301111162089145938901406823225244,2177923469780758495919401224712934495098783,212692057335377215059369014069516081056,25963385885849878287200564486248356,3644646608061341673967591004069,281815889647099267244372945263656179622,30506011840787713996911622384949159,265862394982954168886372903193915430824,4912451970867007538901256017835,30994037522090575153807239197202349,265865153450081387399248813215248291760,4912447133983083493446827644850,34888101777375073651259213396514739,281815158995077412426246040418568640436,265862475835275876673440246468148991926,25963385922126507492925610729969596,4912451970867007552095396337598,1742373338559485623952764124457377366808511,30505942510100885079679265815664576,29208918073457376189238369511020482,1742373338559485614281357567557936155203527,2341300879343272075559443289259857728182216,2285753307370642951204728772212278713836498195453322046559168802282123023660201852122165680077,40891804032532165068693313815287781,1022711431479117998283295535163654971755919563200460735477278822357848455823284327491977091062,289502753103157024837919536668800702811355493076642682977255585981002192263167]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 250374442696414076161417846147485626048723497003865340645759699011629831752236482027033127292905423953756246277007419416367103911781544865123046920905495704478745987437099425311994417997189310741590624264942178436254778978808256207473479577963394951260084866340173984811031454836409901623787684463214490187213182224904913400196665771188890295707272353734958781819196857297837749993870916809926366928604934387640516564590369440932711199612541662426206770384339366028908038977044233371617120659513003285710415799640805884559250455626673968191066432920382212079092782474547802256614382235212761415660437331004489241197550598798802683072678012282062303701093093063735516334410063031650797261810385323072591499949770535486532789343850337563266713143957298591280580376341093893164468465627435763765809279590059958434223556163985111254081018635603882040056566553813728601914569395356590926973192597538571959283507585418205489194686805362463684456988171806128321869146562876624718365180179262657969244875709417445311895975953673509143286160419737603427932796138675556760553029467364145717832780394909213044196148011659693410964559489410182615862275456345285961767921514376842946805951607753030277731438081357516028903503979148943557758846502458196212048048188349824095034514583200197293508795552646559854141997852439685595908180284394337678688002665856721347358700843519638969657635734979839603926872552143472242435350448609785965959546185786216313837899545516284067121118148033211249852625395287054814292120903263821048686100759269530730863444384566724962963532964760608686665781062685145621262919977162379647898251273954976910349457786106537736580815465430356813670007576410062001284521569204014446422083888472950355617392233799721776476323730668465415500190215606363744008393594801374486421573441033853235837682166424951481099515878426435859497981192301520013738640734007488923776425616314957541667514752430644244868715967576852885104039415426823705111401628717746539317164205106135430435355138079782937433833226509949322826250484869846049961022684456873290307658429930186145041872245021543470643631347399966708097858433742839011305664665173880560325956880485232215832130287187190096496309052302591484803045702147280445657633124508801067535787128667970030370176210194052688020571612053600155556073222884390248673441530146927586324577656389416899411932520947946179790256661920103460589177247343353714183289409141992644606900005354778398774525157589262723372527790060719681441692896548699053157907447618109623854766585220187467594383831735994988875203542004924928658638193981809982279223858836137411300240986510607580701166583797196835504985348528593882119300204860041151234866485572770215489649906821027443952096159161923524877947611133005168475032348571304924867994568745946300838011238623483709317287065738944434011850159126295940391515251563366918246590159599849190186685083938464298504870311335052616576159071584517788035806136607576753234514109872310488469570307301747680346360340476662218431131698805907473298829887471547748701532720449719767599933192143888341537929240789426733228858843012418856305054821279862392034011918069882429198112113783837923746349494535861242256579882399097571024852768112035577523427960721774739180565342923167888738743795579077448979598972166971371216865224737190074216761288064527596743023423529200160800933303013216337179378268599022622091724290990417890165699002484834339750768641660539519133652466805845487005207327090698453906618515016881514995505252130825801314083830747400187833214831528)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [281815159173344404860799685675424421901,35374939035030261663501588951111694,134472424156832547780891244640526620986173679900689,285803573386873259675482277098955413523,212692057493869807862486128132650702899,35537218121317955232211248051066933,15239491553526688183530495647613811303566753361959077492199372005201818821470664005689,30506011848043777960030401059362874,30505942506474107620828778805762109,29856974723800339772459163562973246,37321971167507623768772767603923009,29856974740725743986883362989512770,303084186616802718602122595749840820291,26936109651121710621469832621758534,233962301564954213651421278147269630023,206045106109543777319896053580405971016,1030351214270657124560196222562801182081161960880506353335020417636409735688011102090719111781573080913993,27422946905149826026989546490665035,37159692092101738334143883918809164,484814970777868088527394893,19148456740462739592814643741038670,21905774882800077508576728058009679,36672854840491326993900825301063760,212692057929624709955171399711740401746,25963385919708065557903586398476371,3644646608061449813135206029396,212692057929624709955171377717749520469,76562153366487664990375002563858971349117361427540767202412586909178294520245197165069397901556848726,76562153366487664990375002563858971349117361427540767202412586909178294520245197165033364705954240599,76562153366487664990375002563858971349117361427540767202412586909178294520239151798065528611698645080,76562153366487664990375002563858971349117361427540763548390797519941540068844721915542941231021824089,76562153366487664990375002563858971349117361427540767202412586907184452526567823355713682912552687706,3723877189608053087104158898267,3723874771756449871246443419740,3723877189607836879129082042461,32453915507237153225034192329906270,30994037522091017821621812698257503,5159845313771883211573554452577,5397655544949697129464526444642,5556111869978225804651614345315,32453905642403350847562818565707880,24502874092334789106400322591856745,37322139526144040796913117822326891,29856974740725743968868964479965292,29856964829951874786153388479780973,34401432943640363051731204000979054,3723874771756197669658719721583,3723877189607836898917606004848,3723877190198438934259764467825,3723877190198438927662693783666,281816538684205374286563181407927277683,3723869935315211555790528485492,29856964820279730161315023095765109,76562153366487664990375002563858971349117361427540766106286358911001754954116163197242658043357042806,22124647872710854139793449264175849685822740599,114398126619553442165939770599265961623572385295951150837740919584066556037893982895216760,113403480280137212848045024373986596596074648143845338395307040802575021861691554861160569,35374988619123491063346348387080314,16415090839457098117784575761783014996336187515,265862476172011286936547585587996530812,204715715923878000761675388690687989885,22124647882680307497095562130999490004940757118,986041800147826238880531668150429724289476310332003707243231196520094789798220165247165536384,108429033614578361821104138595650284126211324465139105093776748582958099211308661918406785,1484759992229295328476936901707767183290829680346142851,269077612979973023901818036557607845934739362578100468620876314711700519821101005806246020,1287211731689061386545984753071077159515751818330380421,273044542628166457617800247696481194612061258785779873707663315954048508528927298676070534,1269244030291975666557491664586777901715683176440404104,1287211731688832716795413882423629771671471279035390089,279010964411538060919726358908055292006831200419946327927132806787004004757085657854646410,719124062304882813199783376040483988778973934462372509236024842380,699378007617028340693923745849795782719181104074769550875841534093,27422946905149825990960749471701134,26773830569670458164952863059581071,44461359499843887198057044671305872,1682407514158084245976081669907666412060684276938625336780003141992486249972635794,25963385922125917197128446701377683,22124647872710854139794658189995464314997446804,10794834846150292915268020629002363706244438165,20518863549987832881742584932883440613787703447,5376634035095473890889770556266526561442200107093006830452764661735086612188785960941714589811923714560062386030854117528,1393964742453347264451751294361870625446044,1742373338559485594938544453723869359675549,43242939167307185580800907216591009,350923899094260177253269396172833101986,114098215075,219331625674938510949800492043285403812,388070205934956382462777511,32844683807478663701173348156560345472254320865096040034590201454967640384562182756520,30506011840789337598651277476894890,2204283805531990888469806612337144433448398025995100402491834268461444869290610984876914514094,627197160378266951601152021003132693291969424815002470151908614354188025211050933630726820410308088207537,344809043480487514311545957462444667099656794930262166546672475626751485666370966436948498993755583710893885402257586,2836678226448540278506616363211524785903796,43242770778445114142980012639426741,27988293217656885178281753060261673709153518272868223910982896255548257489527778056415,1022704966094808304718994655781189713819547170404705826712592568847657830425525230642901031136,1229745917930489543231258316992091866370459100474560203260858184661378043317802943212114412708438926170340,289786876145961771415217476801295685861,188919649959316047218194938436121350504180707203309,1022704966094837942066637621561842900990335317483133588118650954284258156042151283109967436014,200727545178486509718365614718744729839,37403229528711558739343582966585591,1878272012095202666693228999966471810125847854973480263427699027257385499921415396885321488701,567673334280887241799114860226485324874443177386244217570603652648570140376047951666351950767455586271906996859017559,27988293214940910158140055458304252013707583279829709880629925176305563013090495699304,1878272013430809775748936758431114847895863577074056994668177079111055705846977238212113078638,1643394295098358873855220313395966718399243799819884961,1379926471086041248031374870498493198106442999881963972,55792861160110078771003514011745561224692834878702000165189301550432515492164993051715936942771751598169016044347739320138932017660533513036965632296342112373414399]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 55198561853144872904551075701774807896587956560294678076761193784914660261490050737581199990354966239211842345288895069473019800521918757294219348835010422841439711187294220664572580343690388897909520924263291360781299882364335128110776051932191369128287958081350988393285957847873425030207256136289873721081889786873102221418351344010468089154270339425281466533093961628724329644655815911332600237633050667545597453301326208043770720140273183630880286595235568972508505973723462069344437703786339322409072483592923175288259253337730314736239617605797062481928453314878153585256777304373689987634738062734930389017667819509027002356142129632785141244563715042466739548391792296118072577307876113068911027341018000546791202207208472099390302402191163515962410468228496232926788965596153321121301863150533563401999907551422983322981743035832717765553969223919376985026365486588604987486045032713833728059248015614126667605724635056598389489199970415984611591742236296291758854005971991664630260763226557043761869159188441026994175434086288658719454572934776416213881917320178414451217883963534815846903303433450773408146445004416155240005860526214205470505601276155625859091374956561251482271525419120344831931891519473155840582958690642395935933956129695860927931154191991142817403276494661095291393522804970675085749564014497822717707580751153504759349044080735957470753861615488110805936036482835225372346219785943944049047196774128947505719889644590523290862119620483087700677413192437364471586840475437639515586279319917079234131727753168854149529752664588643092704537990668729819073298279268443703389343356769541743645244099211752423017009200435830825585116504238731994765460187172991932662547628242097286700003578393493644803862724810178824840960672243460932390111509600746965689391221160334850323941418177725030341409053521833432891986296887451421693754562662219986691262173758064963481791314895265133615282778984154191470086840523282182617534159581015739997645937459937391154597503930475139969907876586646994779132577725822735042667914201101333512181123490205017578700448086567463752123236848317625194295597318142078608661766442935760320109040391113141908508722118766178889660143542257682283537252375567166837875998060326603713594599394817234668069878279502738396989777304626343065605718043779606931817497272119847765692575039045961720188459916713547206601208766569085411186943945153299541698388027218078869979858706667114173326882533337231999929021520233906885273010249741192834944244170902193925690958506051528462386695318329348008364785725727366662219790996687703891482404103976620424941591758399797918077379491396531394137217940420670935287973052996820601833841522884643819108851430920937119944995787208129660030755025718507772043221967955704864052307015751433967746003602442191065055261122409014038262007655146404321964957106584212495871910480709078510074301031924395437133689940373552517330671454358012248554304993584861949112101937599190725131493685847010276475814952663572928874001414888302879301670118489493365980918782657882161744557039876621344294390942956598106710674865791382510326824911748756720930092613957025421222614448763036118311042263642339146124087035554408952048178126092172322982766290669754141109847989184580537236257089478215727181872455759865570387822737)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [417055417994056607174661658878712096618634184853136627682901400517861347695131,124841914806479771992930989596599113886169889597690568574590426738417197289793065566345913,27988293214939143000999684279333965613104113619991743701844952609814465255780349647551,187094868518552987273911242206696292330625631656640,5137999137818762867516637356057663023447813528079679200642366766776280967213506609451235388370783669357615813,1022704966094808304719988763381205723380458840036154561253563952475984398989749909270030719686,1022711928802354412594722824661343408399423861635057659118804030892458366142198310528858200775,1022704966094897243901356523516268135103912830039434422732718839755626295332007691946419559112,1030865045940056465660069851986548208335396980938097736374136480263420067959667713488546437833,124842764820490806526382508091049844656503012928940278347078699411306418365575561344457418,125838018377339200351027934919189368686362250982672177575560018556470780767189754723179211,1022711928802354412593066149412035504714918455440830330134397340802803440468678029576243780300,1022704966094808299291240472781993053339657248122460146090562037645756391075950980271973079757,1030351214270657124560924767861548097612175801746823416261167935856728399614457122896083459927166815836878,1022704966094897229425578521786965322827956406452703022558143272653680171441688084755985734351,4714346501600092891179362196176,124841914806479771992930989596599015782510031354774120228531516819405864696446447031687889,1030351214270657124560924767866975851795174998407303306183450181537350430145659024335433034177537743788754,124842521927593728620742751101443147392191473807211164680830574146552917990488388317747923,124842521972057890887872170144094405635527630422866838792436550737704630249527030099483348,1022704966094749010123048178223805078008703600527903107173608435117251727188398364304135953109,1022705960923517487916907103326616942370166532180289526044428526286653133913309155757973314262,895966529439603461345107733905325931233490321713343851774612000670434645874326528949300788067514683235031,109370914295271345105847074772356772391814894478380120294190143681605074735473341903839112532633066200,1110982025155976882092804117522538845422580401498906786289648609860645265085638206548929480407464309955289,125775294731143934538796492280359121346373400795596757325990084219963363065330934315461775954574580442,1030351214270657124560499809046801473560911366115185661422622155041307774625385190370802648865149104429787,69148433394674647650117921494224608236887941786578834513857613681092634916172715814892971942565796613044763630300,125775361521479526593926287945530655746531768604494128464333589974064661296468084397483323233986419421,1030351761583960281857444202732786839652574948490805608832691380160193582191767421538062821280013277993694,8367245195147990190015330582461145006383564463064850909887109208824575325163684386392990261398858697168919263,13350941679471782763974483485067267730254470212036074525807515593682800728893387398608364855892704,1021392235168446717973334613638595626414375458768763871584837150393103570942197142746118326396339832232673,109370914238232844766729387811688485462663879259980858648368631490364076547812075684183701198408784610,109370914238232844766729387811688485470892004820034892194102094286124690659158142895020709981568113379,135618089907402352421593808114296742608468427547818151052557276214550807055427560348549431687522032356,1110982025155976882092804117517111091239581204838426896367366364180023234554436305109579906157093382003429,8378035750389123995693557475614606207396966966369724949636278351964002425018659635966830440880870,8367245192960739465232318840250904893983984678946777958901574400637492274984816485043654178080154459618941671,1030351761583960281857808453155506918036371544258814908549969077123137888883204037804238440083860182538984,113403480280130879915769024824541864262966236313959229831882368648869644872289858336856809,895966529439603456868227249535432104847176778991245265382725844013466792258075995851519521809459659119338,1030351214237282327124660547834076766122108410500369289623529353407446263799438425652901837458738067806955,1030351214270657124560924760450854386423939294638280375705141833247449381013461024370798083420726518881004,1030351214437531111742245905106650852833687260126608166418090584224200359412282803146652318581970560359149,1030351214270657124560924767866071226098008465630556636910982334481422523022432945608241402015026986359534,1032590958879335739025696821751672454150701798641520429570438759331042761257017294348766270582669389077231,567672882920352889430168590061424317253621310506910370247116170373760330407450160796448809717307580154543655671569136,8367245189132783649588223385498865676609073220101587258173748772437544056260718781183793636597924770951469809,337644682622688423272246417401647569651,15386816557235698162663237090593256636202190723805883665942597692976471551838537593217858201033481,1193852580149251416872184917986949095656745735615368802481605856898027368619631652812088826208024688499466,24989711416489013764852949767592716,281815159004974887521045105129060309774,30506001937268728167679700815878927,233962301564937288689946673336139389712,1110982025155952435174289670436560008678946184458768945816162529976413870752154835735668068945419777350418,168453764646711933323742245853856033298271720971034,30830500683885788332490530710002459,1379929394223109479364013842871753528106829745201093411,36997412991305459100454209546623781,92607651872075749863312456396855254683266953745561107578231591,1742373338559485623952763962323389245070120,33330491841859669517727002784540233056344260908061749645161868429730357645672196873008,50910071739192235364415696354438444370784857522559460183729585364176214856,30830500683885788332508126117272403,8459211355100812532990036866383314388966477390635628100491093980913629012557988295978039159769182282107591511,306407824602886145245740452197795535706,279024077426560585474486447327024222548681888255850531274690335055444044987071093067488091,1878330697694122936335825052868846532370511787296927168761978609620944635790371301784784739313,8459265108427478330378761182495898141122310348992668384586516564653100981066416039543741313122483122416917501,758641884356723900764943638406640218274975872661839515687937121279]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 3320772980061765984527739611316073199912867939232324495894482721905008249216856047940857189323895443848820262218476008575964531215999150851233696828795389234387310554470220462992144153110303908934645073046928839422053974694783165212024226356437736391007960232309324219843596051925121990088422516027200456993022967051836175899326279293854413306378921090639023526525957480041598484064706891889040521340761040169234280882897233585467160118483138844854469437339656123110188865756283752301423915755402277255455039089114420318121065711369157095933461456908374687671799963923613230223267123364316786453949116783676257088843755705354491294302096891319102026491114757142744869878787392219093699104815736286401726733141011742838163259597709861670166683814172127210675244095311867287353947174192150821092784194469825330446086409632588364670876151353428809545430876567954325542567922185035061714875238607470807244739780262989621311081599800885341012170468873931770921187207414015471983557391862133564379466362148081453524958423037375692235633194620467035247231294746829176896097054717032813983868326148664957840943933381594764804687692987836996878196261103324637221034942717548946418771875468927025675843921507342920750449829731634996910044818916768324844987188652223318787799265286870892463616040132026270524474239558463816526004060962450807460996398707842771665843588058855645168383377686547240156954640176562878127441056482424974646974794407788326061224570706754253785951840909635119461062049126347585294835186879601546399363299768385407258166852867809967297589790245690243854931279635391585403306646142569275188774299758696856450226654641742782377505209040137860592605030278421411633920958274046979108487204305598145421560225276595145146065844935383569304479738963984010025781294498536047312536327662730196545310276321866638084173869978246872325457989489793900560784354760906962853580293008093801924253544922132136619617242817593295154540453657981733597923885200903662772519012269504597701163344388385281694856127542922396762915852572320548808184052173682928668037069923676873004941547856923923517914025611658710407595896563661546699339228634218828568474962870344807442154687572923954130047206399706231599254695278143088992103777930671685213019619513724793226186281240813215911546091944671717917229678294293780082156793366468437336427556863811782391740460252033122564846763901576026200288534191871190098368801400261470983172200949844525858021347477951235385965920438222821999471918785455827580637369990497741716514852169297019480171308335936095759040835997111864276616890815667187058085893661363718724066269962858803378217393599178365614171576656424152170528748506451839515547169952854729417665054096988304565296456606154964626933156292672069078676071701634706411773578935253005120810798797850384339184510974728873604364967046541074776074467241121207723734165744389945505499223423813822154302621802944931873013012510643317701566980991346486937126434752565021126700939225345467902574115168998351914054264723105895535011908786601357516008024459094524413073017813604850749433272)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [233962301564946962457776897199837289550,33752148201164298551842643976756447,329668097554835392978500526735466339553,2341268975356205881830385299460412090522850,303082807224774321836418643356385811683,30830530399284353119635293014465764,40242687687381390649757184340434151,27988337647437743761189084905866644972342696485958931379352101320829836055296831134959,1110983392521440068053757057613599393854047446538740274165352849622213662524439856729997402406086242737394,168458403245274023281769318819025802646413811916031,36997412993723310739679069849525572,30505942508893287263437985714707782,8367245190499915513637556851340888655319807676874816227533829676193917176910010511468138146074936878821809526,48253064674209843800678290306799595847918279430403657269824426050424168496217721120055023895241869927153863335288,29856974723800044570458016686972290,30506011848043777960028193713593731,354247131343001714000621606652441075081,94768635274,38180582139327462164483691157760607562351770899820284378495921488689951663576310847287887891122997513383646273497869515758988,2901992500205506567318049298394829180706189,15386816557235698162663237090593256636202190723805884201160482457711426948695776136778534344564115,44615746455972551475010088732260327536321845102528319964739440055253736852,5137999137818762867516637356057663023447813528079679200642366767177694380787057825998878317278454176465264021,40891873363218994112033057020747170,212692057454238801643807279340403563939,279024077834184925832581763143899854746702492144115207112156346443324271848657295589776805,8367245195147990190015330582409262006675787476364768120205596198072950734458794162453635135196000168685608366,233962301555014423791446169010584722873,1921986594551649649267268345641602916654524,69296061313588696172667483922875199733498490857293931124450166771241663760677714337189351136849126551294346108361,8458991859568632265088146796631445262472644069657025132095265397672798373026534877547913470728804828927073740,126048801236881802056209343292380404337054185348795860309948559542740788570500009761129074897922924020,1032591779732478683943763572152355034091825340315270095447865368271432852989023070259027237571108022623735,126048801236874839348537238246139958363771158649086944576469591084325200093212716615669594479317327353,697754600321351232491520705419557259289974336633261134872768159231]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 93578408451924010352930937178738307454068766749294973634668876019888787484797856302037044431445291897132700796294397829651997946079848982996713089830446799737229648830935310247926338920529890199472142707967971942091461252189638940468529459679822736752478322194374017415938958749898313231738896363598280102288902542067229097481508447451058350959685901719804286811996542162924930735716905943500733489668138624420050363886551296162988618684715929115496541963583678850643745267377333437691368280028021885923963947657785042818958417036670201782812384892586230061768448778999947296240123628144315012591987039605467386299095591160851932477225478501568483078551677746624637310728310985258236141639244940490146843157615001906610373588577630484544862642377715496512886660748824581090911441877320316124763751407891633381702721999168737068538333066102201235240103899015789627730059483971375267923844395198470226382778540763594567375341351914090528604210559585189363416769553136044400044749486539169316532640192031792192201971358461911085825192981364253216864856662550539405196542619820066466192000069047158119126201767238721766691335252152328107215525041520598968565953118671696099498991395637305559907945847166415078985179064486767510130051650232420713461786537102361652855637040931323468314083276842621450439042445177446660756586271092587337630177675973893612927914892151918132409967149953124747286422404460494603427882795981911644976452221283383619240855647783162840202401036734315840425743043033599057812909923242153142960816972518476779255538127744647695860089917184175167387114784664731720741397285156186230760914015057583650104296164084822792429506388501737302040196256570126541790754739833043617987902713389078144115169803704365026044195700982776620976814273755859639728911322742285933133638200409316403107772549550673886899468205905779712582550500182911365932226909634622897631019148037190194528905987363734784280465039960823988593715151563925321104877276477740799367362242674775358416620860942162699891866865908282477064256776258006273824648835850576979846756931623699467024578049743955760274671195853156835178594597227414189284621074862084379992081299132335002363730593144208270945089862133272538601123013571058377131333692597106761384148452963778587284342536260781264783107497768567424467171919359043231313685388975678612963021849089966494652121744407970412064527145621128414776141254700042654451407997899762359670857886904117410463910467337267789179102426707184649875151486036603121696192003476063717060080998746071895436906792465667616965467251428422866718966926666185754771548040983736367519911292238170145300651203272487329439750268588485520887151550702861889781533999240889512415001656500557478662085887809165848782836972757813185314117920162342586073975148520289787343508700735783708597977524700098501166569497171963812732114248876089183733857659987719961999186551244862497849512331201344)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1742373338559485614281357549521543923277422,212692057473987812062000308673651187312,25963385922126507492925610730200690,301056916859746096622607989,8444846457833155153994153986782395773193737565351790048759346606611820229110349619596271701991030,38182514099434170886246355925210136618402936269895931941690907475704467919879648981310375645117560585026571181687,38182514099434170886295247772581582743193231898711245898481183319889355173981220994878742155268862741175225917048,38182514099434170886295247772945833160485556099508645006010593114884806456303497155113456982094907294651202510457,4660951429520617016254363688661830867160530345059867294311325820045724945103313061868571916174101202656665210,4035078225666389002887671098459933206338582197090665271248868411111113850475395881545527140624242344358046254843855740540,4660955911744164777841549648303616905892079828809138963991945332980926410320136632070544777617720304486948477,38182550829008197860077978200712400994313460743269189678185360416462174840297107312242719807103891982937063792254,38182550829008197860102422632792665244641006292327501323647387832181617357627017157869687209527096576887241154175,38182514097194426144117443562691932894327381988718165431717118409147693423941602084128891725735733595942909222528,38182514099434170886295247275258346333406589743328997751660343219433204376633503554414765262109365728641850384001,38182514110632894597184271312288518209378934233561881046036083987701852947866972066521653613369310179008975052418,38182514099434170886295247772885124757603502066042410415351569422435740143366286996557060637362946975794808856195,40080557174451183692190109838810756,305989424101744008146033748434978375362786464020646265319601795394578862504607957967618239405933492230515499870726157666409881221,24989711411647997950219589423767179,25151990495518135063633940775214732,1021392235001560504100124917571532042060357788534598169263122660165877210953010414281508372509144641969805,2308629782568823608051042648757317378776718,2308629783948037376709519607059730924838543,3723877190198438932060203425431,281815158995071367797147947480680504990,279012421657768266415402885637108192473983511063418662015497768130963881227393620314168994,30506011848043777617684252483952291,252563623901301424001135972223662071460,719026694807556924234007154506438908694956890201034592862466007407205938512887353384629102703875467615924,30506001937269171051664865461280438,3179183572912907672899575455419,26043871829302538359198280382488253,47371563053654512606910,26044713632156326664020482336890561,13732465152881297704364014811889153839608921599601142275778,1742373338559495534726633307168551562157766,304676168137035910117039816,89890825980938897882577792926749163330785217093324,3149754724271982700746730522755637998273687227977468648976100680190230126706302675,140912934415194274757947432848311656150,127620654972331790884080276376581578456,281815158995067740428888890052562919134,413435369214205503168631346237070738937387997153650652473257104284905890127583,8564433617335172740242622344628027419607441123,1154357433233258892851685566225105959689961,167498306142263419484267940755495362283,212692057454248473050220074585165700846,1045463088053798120530050204850726470721279,34401432907372293261343948778249985,304683694895105715256172290,5890266683863506323324986609716747540029086844531696444061385042048723279217503352273517192764770616629894921,1372146123917412048233636638166434500615947,627197160378266962543416711328637783426425470634753516944352898889208212499430441446016521877705256869644,47374355643907492683534,2308629781919707270153823796044928323428111,44541984052677983956524303715147536,1287211732179677796200997457330072331385400454232153874,2308609179291400986568655659588873288687380,1392044020909674733760889116081112574809294250033646734712122405882730714923107098471323037221910892499098344053825871757276021792536,303082807254493345260005144928639524633,1306811909468532427624395852645034615643931,1742373338559426173816658737438683506417438,26045109764504645928578820706049826,253903155390880393044806541060623802148,5137999137818762867516637356057663023447813528079679200663321047215142078674102616287281641796806706137931565,38182514099434170886295247772581582746812176587868137195683680995067021853653090165373091634926841424477404897072,18057623305221283370052044816707661650173040875530056672265705547240872635377125800360310766837554,28559851264043388645290593989173043,26773880087272767449926807406616373,44461359549411616743750903688961846,138253748573827632040485981406441774903,3763488853013203693685460868920,212692057929624706413396537559506263865,25963385919706884966285067473133370,135618089907402352057343390821972541811069320018408356057105993892274646820712733522504878211545440060,135617922992669974996861532035712878201176526405292141375038385645054518978244757416343556566632898365,28559851265248772581945684219928383,3723869935167637605399876247361,34888131550802225155689387042217794,281815159173333524528423154010167713603,3723878398533656487157964775236,168167545183318105768902321348031323973,627197160378266951601152021003132693291969424814413964922163912008995896092170144775253574734465290444614,5890266683863506323324986609716747540029086844531696444070364508108419005885952265349880198221365084002819911,273044542820850826709538298659346342392778037253850489406212200408245967263243219807772488,34058955616642829702115034046393468262552636770011649849608951612749653660801734025033,14318232739661051417947862645639503644707299148,37731428787162574456198501842651712946207993130770623624542230470614497969303883734622605001916161197499805605709,2236780894788521145476621974805535218486878413340669995171052510159537683507975912359083908943,2204283805532183572838898350376589570139429509991291031051396148565984867801236826416153632592,269077613105961149592861958956496106356440043840122310904228306809963179220906179272646481,4660715593179621846250450580781324165265391038910607229761621187514282610477047228077654078893244604177239622353932525394,5649208498381095644455894617414514130562238766120778533137194030274094093214982614959044752443625475897981275713581883219,124841914806479771992930989596598770565261637422009473553124451332578207194118097616772948,2060145019191591904061881327445,5278679097571677947133996212054,1113221769898109867532628435876155296102332386252353978323034753812669438065215725059797469273283436748631,8385593178060704144264292738872586497574087456865113153258334741377292960496641965854010340022124872246763352,85508105368150102447628187303475393256964313161561,4277164151736871524389804977007295786963162929931634006868258114359709367409693002192117922313029429808327919186280030043,4660951425692828107192511914005075000737652464444690541562891784549920565296820251256309129256553542649487197,132938378182530959275584872833445011295,9220451053722023899125024601142716792749069172072160173921,42090947690489198524358637385552327526813573599885518377279354934906187177018225799674022013219116927519383756642,204715715834671364975213941032007901027,1922042428375326340272308839976284841615207,25151990502776707549752960349839210,26936109643867417779956117622103916,14151859410573505557623997746793486402487924148336810043626032529352848555265141453334748611485549,36997412993723310739547111274225524,3763488853012987520906568310646,124841914806479772986836406465441176429413341085614127419583275734480541549140982335283065,44217762628805878349397486129553274,2024929152521211525838258994897535119898751424432870822722107374307592131995083544638463156098,13045727514478734424337981042334009654762817746528887709575,303747420925522479700060763953562918794,282480259840127418054408643319870988174,18824324424095979590810715439767439,27745459603411920853423233866118770686526257046425821913463729840372538308564066246547,2236780894120669421890743418902335408191603299944588286356302481581575808060334052777524731796,307071221468006483743758749000073158550,1069699889406013868998261841817,343615579006593158382684746884321714074,6899632314545788684410190084988951309749044482516424798917622984912952959398925828183143665964701650543714211,7185405071093244253735507937963105002767228289870637864653794576768934,266529037340689135331563949185522999208,330331981088839022698971770631819108265,154206026144849753721635833526206341034,3149754724161622160710253936077374614169941555030741494834998458180026482060435371,1644360053834075383029894745736218262577069,1021389774578151303809241911968355162041049088254439379784395550017458090087629320124074071840222515568561,308697109349915024624274705113990988927094309265904635467598428207540887734392916897519771004389275048864983564290178069720833982,233962301564954213651421284744607834049,11240795292974764074968074482381167182811766722,106066542606493086379902592935316510124457564058732461224697795,3793058794840276224930854880365201287340573099574687000539073479074474388481469066245079328047946739504658169079358037961,253903155390880392306702568941386440650,114398126619553442165939770599265961623572385518980380894530091061085394739253231120555979,4761584729042575204122708125802731960022397374035566793447854366210721437949221529041104653599087338253061499305796837324,50624237592356029472742966315331861091863912493273993565970383,36030374943968871308586354910891138463299355672737144817837909973194905533878795635233996073495445813638398122246445562339280,54885302380476906034951859200088774008889374256860503805032970678738362321,10055266896571762584482411580218582799502405351552472121013211339730635472235823697548491532782817529391751122,289791501119667565757524818067067641812,37731153544920816982433188736663203940410536754133911931126586770091670349718694615868864939124345037153735352278,28559851265248772635991076624146392,1677031139817756985902503183017230333517785,159522938108124333534026934129469169628,233962301495612646489965377941788434397,1412935948984829909740118746747553524223932918770442206,238297292897628708026464013625290283365822610379262767457813453061738152232919686064006879461490104514611632570850072509823426530,31402720902683436994093423991358141433078934258937333810686387919504586473304667319704673938629255603616626709778639179849700,233962301564954213651331181950702231526,233962301564954213651403263748223279079,232139437557896114955821032,15239491553525362792105833690991060860017289724366391707075839268827819860495799164905,1022715907388245675506793558534681095464188032751243980002184863066736807666702347130316005358,8378023528173265870186941248103371967377481137591644190776832022787098504915049495253292411265015,573443834179777856466120622385216799628903594674493585267263208567328464660282119546800126869308722126842,40242836260739172444785331632644092,2482854356947660038910742402594770589851647]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 245071988144583587614275622183467929462961030870940256035110741578365354629357437673644084481528304897872376443755231805632542869226575539966819480172730832512840308016346798250081797047419933196041574357597588013594644515711694887606598455193969149904972929275881937405559610750173746878685145214173657305999942146142551777437883417491137727066338188367541418824383855192842636242845841434753902264195597376271611800453806238132541490481455701961538872979172283250833887510345497681474881863313644215655146494267302372702812205473291018203199885845868251019005787997100531245196471192091119456553686952841798324643189237287093801924054633141850094027811857096574109435795267926968981009643956963421715119828407454214398786769374670228468071679633145257531956010231118841997191395935970655004409032638127062466209389541212753396698647887864426780829879787399220931619048588319636244340366867294241385170787035359150251154677631388194949392011389479632361201971058895881341664485078747138291379277884012532279998983123524005600406153143499970402401139788621650816217237394397606101715170030020586166206147993543659779925218355306261127837290908180752142273078549658278725494146647882222183939802187219817890470328113773665120098914011598284965800538611970885630010075225733821008223171426192036746398158005768417966121496288716775421395804814147920762712755452299171551447490324263015478241230406167647310048226968761676875680584567423672286311803445090385778157077925420935140747612584311148304233200460170513148957445463234748379224831284680276159575203744960149637682377229611196500638006131531377551428675159210464160431778582476465352660660586984480518694852542701611432042883545809350230608068613939521621978815782792854267343575001354364651713802564057090403823689090832000526077227679145511540230763648617227667494218063243243420770323058214565018951372632364478417613902063761729236146658494281243484177454575005990393426919463764754366708887218629839728240051210484707449647253724985497542876762162652138084957080368025810985053052008867849403172781182371719965860983091291895261422418537121126053707216415871391635626576932760830742373011593846887430082328003621082198793781871795825151494339630739545297116949161729066150806602083322729621737423316692195481322138327822386145253036991775902026435294816698340128927370252880845451521375540583691561954680818618204182250128257509428137926731172054235482686758111116644237382895611879283731835720849770339328690431394908745910325756615414042305582968730757822238195848201516605791495556060802575424737953346743638789581811623244261095572346594851949175372166650242256877246502896624829510565408278921875594894124534557808041434925304192328973358525143041757520693414041685536348578981662135274455270482761183949813811409780904061782615890760606640468710209052995827337999675403851987475520046931236020087829898592744056746737057308008776018201708973287494586291604034240275181149232908869714322756131721919229128153165547102418357506669141934619467810437304566197435856105819217238878975547880516952994203899403977302733677618324005932765575471232592186469814561638384952269063056043450056067574837585938843575655660866055386445977402425242780055169476737995669515931785736387616849399755168445071415043639053042656442295274527507106054453062274544769636779179428322223079023844771196854591966650851439426675705248246599129627559994688373934974598338547902319841407608453892472164168837951555988680744345393857934440357350621215227717440900077530486151976774594870236830979353124038453856833952973091445310192428403033)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1021392235168446717973395233103201269412571730097061576684540928479794366399451267039793038273661767262397,1742373338559495534726633307186147238093160,69453588510942876236171784639486791355295996026382616683184315051125768314089932152462297719464108406,2236864443877958758919339069665666225102878841677317333840829152584312211097528224988705333628,1742373334827225083570254157151570501214591,289791906777763158809924318839562707329,220665883638958728981813157163832844674,16950243382032016258489582540312572082906767750,76562153366487664990375002564521579472885655548019192089532150126576981443864407850609046421372412295,3211666673355196745085684786210872366706303369,2177945404801116462586411520497713007829387,356243407552692432836389369606797599117,3763492480381030438511077400976,200728275761249002707384825279825781138,212692057483930019773542571871187149204,1017796326450663813898155357799849828476367701811503512,44945903644966468406768773568964820125790593196441,2341300876746955265890076960502016124559771,464094408255531338666443652178371698623193615444868399240519797288367884345756,1287211731421191101324133714706046450190619342676435357,212692057474026499459331585067008926110,10397353766926175227010553861101001818588559773002118734239,85175122133508940499292995526119079468504206339053162094404002,29856964820279729855037263354241443,40891804034950016707948960175268263,281811183622982010850828977440264823208,50623477474566663687006583081318436865167490685534304268198399]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3144732000964018269613366832149287957929241617598865849894062356432864368004029773607903152291368435809109720876016797177675960050001647642796109702768178864754813902254485958139429435817968976817277675328415407251180152694380881043826706324642160939310723587145232387392081712970797943696469517435424813215926873469626318605185106673461782904032072348622417770975179243687786438320006794940468518784522722505181022427849354107701843718721947381023236863593669612778358853198380975685090946868736954945124195167075833929946222470024188387104320580719602357104248787445372291870348343891764352691425544713045436173738756745680229179149894485248058531806154343169086119784059508218369281395108401717332080670815960876574712826830161279618769556948572520207337106029056508220069255414948852548115119210589448613535168038755403963888425657290167102295952773843367351402738431312452521549628148028825054961171243208956674031708701107617445766146122037301822140608471122975717284742056812720724894625930897267385707738708825818922061336003271488875893695346578011174522824511655066933175239042226790972277247425810173104330711579471084485580041058426003069314870043945221433352903949570088360997333662858186990507924268923685387258574322969199529236094743601723513188095287478068851437323587776776997401617288431357563880068272838415572453526206398916871805814815142736608355755951073329694030708631263430904129999033257493801856708178924893096087448127886212031182875686015541198874279226528297836567612159008849693651028817287885911046750334528645846762510819089962838085365419312010881486110545868962676492129988028553654067289539875106668414681809110085921304954099221406001960697628743635715647921118762189955265961711903861773043631034631684638923836792461584627247805836306716211331262271887661292049037359142998511596228915073443219994794218546911543166161207680190007525353973363052336324441421358023610744489992425017207075235010103058134975371883607485624908824365359472386562982889343597325798084847663960798859308173663937486262117904711316255147883928562440768845517673761450205801031271212987574996449753727076175728079679846385469178712542978084361892156512283903113320550324491875013089855294503063388683930734500483532483355680315317102347058206905694410473220453038996450088291127603377125295885369730358057876197915862785485859184423685018220334395578339117090724508963936912208703108032257395697370614118379425271297408747694595642532648509196735125856544645256624878994389011335949716302775674584105074367795393213349827440411358864512383771963511463725650993428728124977468946364109461807874174503014797820128666066698767687929862167273876629058545838888221378194637614214631800890722833322463002498829029091645179744574907022700144492803073985082324808435978208756552947195884162394345389638090701127506756620089131851295816754807422010868053454914618352245277325)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [212692057929625917110103585463821410818,921570136329438242433468261916099306944085352131808833627187749381,281811183622982011441178835392545432070,329668097554835392978500526743519404551,1484751216127785373920747068845963134423286490103030282,8337787506283837963453688691096369794878494285232850706955,289786876145964189709578563828674339340,1021439534465370146627188229958892848841565290407435628210584977481905458164613784315215015526265505980943,30994037522091017821628415673836048,233962301564954213651349196348943278610,26936109651121710567420040023548437,561513463624349763156236825984142483221437931091376739785767122715626666305891478458172085890443333218787316646552090,2236876381153342665850101622015478029933580534232604541030805881829670079776563763869043401245,233962301564954213651421275933482197535,2418022518826169056739450203160608052528019817233695905230640116240502736331707954847080748796665670118228835712673831373016328839713,121319354978374359577964099074269142554329829450275,15300377815773896385003470747886943697042842692293502272780057233144896382968953053733,26287161677905389636427190722732582,921582193440431338822879711444687891344335380839048997922727535146,281816538773337057115110561200664224300,24285080621947615240359998567034306086072126615079184765267566193472371028067869008441,993848155982842753663655574120842122105737084078760506,2373971972710176683570887388938277423292990,28559851256788653135966705682489919,3268310416200443119517873316417,5516518345920857878089835913797,43242859928264339102089824987947590,204715715834672573900997509266607874631,40242766921589124326005875112583753,84776730046938696971980846140639459486599932551758,185631939644418413812698728752427894909058838602319,1520674927042515682409854930635960743669192872205722194,289791501119667565757524826864502841939,225985960004830868458990729612585247317,18724891093981096280343371194964108384785140818857907595268816036432855668142820844162824970707545,627197160378266951601152021003132693291969424814413964924721807521379648275647288400183416996391660298842,9345965987120076292770386055158565838515302908635347112840673525383488771889779714336635585045085,115932032303654298558173092786543214740122909179882262937778932841009121375040390608821397757360611935,34401432941222511394496344577286753,9101164752265113491728479855169977840867268841928710842278090381464181227843027823304492890417706484061708898,1110982025155964659876946110606021234748449945229940477479286614243141448242942080261130900387227209572963,30994037522089836995798518816285284,993848156205877428237341806108847068824440280237318759,29856974740725743986936139547648634,124842764820490806526382508091049844656503012928945740146454862567546335627090642764046985,252563623901301424001226044216209482537,562238001002681508398550580988277499125120602050715068556026924144159135673244056416585915666536763335532,212692057483930019773488528675658572653,348932166708926524136348511668171514735,3211693913225001301655899609648774404913603440,21905774882800077508576728863318897,1742373338559426173816658737438683506189170,25963385905197413947661485484057459,1034939117892725411596363340701560704903482252202826373305315513930151329672243266301099877322,22343301125142692225264484294855518118799479735083957114227028540502606582916828996559,3644777174116057581337192178640,2482854357028789677329333220856673905943506,1604408734238964923575778960157139717014373053010912216,281811183622982011441178769421579330521,4660951425692828078671024062929392744348815070731921053287037187326720565050350462721564967277525258679198682,124842521912769623787324522853958786636552855131478937590133256855823563267378057931400155,627197160378266951601152021003132693291969424814413964922163911959988588709848655175953323671176819614685,25151990551134626786881976723514334,1022715908481019188413695124916102477745717311979010455004746571307008189297247079669854381023,659885898241319395682204485468419370599595443299563634155474920416,659885898241319395682204545361439018674227302535754059797380998113,7339764534965310481204711848760253349480451116759180183942358593731333881873532602909732154010041498235675618,7339764534965777740598992577630250364363835952709662299162230175970270965482233399362178860113954048118465507,7339764534965310481204215072040276301333948368985563220169388037902596763471025629655747668331932924183159780,895967350459632627100184551850616863950250380463546417972528061085832732794150323133531092315458236425189,7339764534965310481204214525538668569757379752399388719674067734041612293927792123535213657029827771525866470,895967350459632627099759593030442485715986748171379721380308341047563808286617786755207103192284853806055,3644649025912854795834472440808,60127351070435823462028999465226150298507045856498846140506303884612040222317969108093620371689647847208946607081,60127351070435823462028999465226150298506493676334727849104137351720985737926753503870302748298040324982141199338,60127351070435823462028999465226150298507045856498846542338894663975025994743426403121890789991995596726905971691,60127351070435823462024929870153958285534071983039880416197215796948555114149987981833780112115614962353994572780,60127351070435823462029006926046045716426461739305382461488729843193375832697677658164637186419301094428290163693,7339764534965310481204215072040278111027108396367172902352856955517004261074526124571033704119655903365538798,7339764534965310481204712759527103380300169743960557738190303542551020844500694883773364049619679636185261039,60127351070439651250986954656949061262351150382826411573103843932301945420586714184310838989097717415950621451248,60127351070435823461963805859306287747340727539095459907647411364646226812557802615273714652948997389176501543921,60127351070435823462000480961557467493299287616861114042659949580252323136400547326659440517884160953276405228530,135891329333265364689041557113788461302529688816642726738332916793025889506736164521610848026361340915,1023631979743738298860265739613093855749024674658657694453077303429284506576376651683813552321783707214836,3386896924244619241510024775570148587602911666925394772464945488788603792840467445,37484279964356112486494038563169270,212692057474026499459259540667647828983,7339764534965310481204712759527103380300237148766149693819796821966958884387942235486411302442296174509663224,60127351070435823462024929870153958285534071915635074824241586303669139176110100734482067064862792345815670170617,29856964820279729855037263085741050,20528264792885067731824038988260347,7908552191730848216084196341562022751311012685100035288677903260908205850964061381915129881744053759675311100,7798464258163324783526876938587520768459482741794213889378035348865740218517734542172526946542226908683281405,492563259969041626329061413386222315226877709605794100494246288924736902006406817749858969824732767284063368982406142,690804603644619989337720492279081378769134770566434528341792443997470477937166218936839052990986666889803186235876351]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 10360185228751218908687725914200118134169800059045884208945724100289558157473503515575780359920350012345877768215569416978904767197122572824923867059409019148361551170844225004041315382465708669861660524176680592936342599624917923596673249895034775092748718535429056707619972750294632664006521520483189016288045294740818340404063250213477989461152122601446200559396729366714971873143760690694361905833011039863609472666046703591495270313973986428744605436409320495950359311684253169828792718536309503352515653627752540904090011460534980537077586954661531442161887950739137353391433534964920200133012011848903543515898132127667993900153660121512737881622008355220117140889730029303788461449136272190700104600741759304083622392970421025598814741895732263247204704335185726769680577074789089007718254297552277390813867556691428191271099201735492919971462651664498908900809103334705147420366298736785799150321629219999014897037170059703302915054492888005093549295807142819634665652308905669326621926120412078827576407504021103193714934441908966544995984148599102352789260936249456297949155757415249036520401852989705160763225700444466762422758222905569892585402335262085435686144588955278719441357732159197586186217505485431495893581667949237112157811099756449330541283642434520762742376046094957732085855215025459003225523495587432421083387305508261449474498133154027988223572286862683354130140015099223133677960559465641360925182572305286177863611278324549772056829830720400033533535870200483173411571233972054343493073935260470737053444141818833310131683694378140879012216584894532036783657018020978246354061133715684890499527182690379330362204949409480681948271126734653831042674548466052195884914194988454391339414032112344347818084106858328805061370056840806585235915073037245186018611908082929368683796993167855202026732700523367821117606455659957743692695978211730165317263722136873790398558666802969763477417188026179299775892811383108841301874221665133091052227680035994391948602742233480460240146705248968130412951334875958719140545413139659682283381133678409798299432727868724626590993773151508620032345531016547634239149111827306472750466467478090625118928943124685750876493804729028443475094713144300114566911102829885377709020262542037063224463125422746599409591602524233123296490733549257812589994762173207877099632349954694472093982991181665237840207654783532490543202962334908306108688228420665572541969747702161321297096922746027361894876020361305395205400024378957412916712516105225568115618174658928750219507343112000374512215378504436701827147547220476352942644508871905502288231675683661803432964665655580638198194183028201417519599604970493165288715803746286264479135320498325373782402983814287426161484988570843196576680047427960937090872608317339740008450347759260374352258577454469277567841594947489617742816380280119774529046699567900075429894847712545467455827819193005674860835918887655794783967097084669306775121975242196123116881359386670972549685192826850141950412196659742282906057524944106892096916778078275325157222363851815459098267835707920467490552686073224145532874843795794735204487075390784732662715930392213058504381013115177277832224381909721793773700640)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [16415090839457098117784575761783034788082787328,610794833435405113494574871096693613574995737766510214088217225371252775351914865931210776756256090785234939243766785,522136709453297286753291202901169286797531360519884475522368348865566001506878029637648115625439506687751605960418306,492563259969021465345405536393364526220144725345180051756025905039709000959634249402021026167939096796575471753077764,4415939601786595675776533492625022485228790790,35535793400701528527597490936438949278220467226392216033606200595699721009013753941357230320689361039477795178049945559213063,1125543341518801744833559285538007010827530207279195144,45369000936456476235172629053932186464468499459398156108706007693062266649515014781941858980908858431575264009809665449894921,7743890154666566430474749309282376404929342542003807213090701281612417473466677975199375138759692,68544123977581758197782815671892392971366934947666305546033475694510452038035660408659786117766930883194535814161,68632568481772645068182443968295593154921747527111845817815432513503882069679661415261885415098000402,30173795707839899150107189534698770379225576606679813187318459987591484328666383000595,22124517204281469781004442167215627727972869141,33330632645039850783408071655171106455175171662134557171765580412794639485163580957718,194385115160649109284937266895939258811567102305303,15220635152837189236688438504321763336244160457631567946242759851512360650979707216690625498326040,112496354532402129203304231190930091179697918961329848215577625,13731884477819852427871135909650761401040211640605231817754,60127351070435823462028999465226150298507045856498846140481783955958186000584235555659215424751748021254008972317,4991683760158784831758849025054,212692057483963869696599867879135683617,33752148201164298569863641707291682,37159741609703309695206128017843237,117291082251855400330199979598382235847565120021548,47373851183566570333229,117290546968631103260647884819991598511076786938930,42269779647145509667787327188378675,1047161335086443204979784487026405335503153208122232325446231930128066737990214254683520246836,30830530399283614961624373072929845,26043574681372147396584235627783225,960848545539514261242746006514462271679170319543804995,2379062470354992898660353898247304020412067879512263166373260952654662566645179469,2515580616927134278005666283063543763248216,29089025011917566897761720413243442793679517868562349543190118781950458036245078865229764278130167494637525231108407368459353,87771179165030045969252852661965566164875549732513124825257482340279906664479216548112795280859472990,30174455253245495604812845705966746213402159666514927940491368750704049191473975403621,1780225902381883861015946110407597286668939338098350172768637402965196775102496333061207515754443622407352675526194971499433721701484,68696063734378733834597395168848225561117679931141345782441274696808545386937679869608126576268069628615504012403,117291082251855400330199979598382235814581113365621,124300600438,690814674250312645012928741548671408685420887807375028127364210079923241852109510654572715267574301437546074403349627,29856964820279730287382827313308797,48253119771931322661791267064008424618801186477537781982375255598955845409157559882157205182933469585717946590335,562758154112035073624358580758122133678843618517766968070318414716445967827548817575616356393983838819149848292467901,33331292224823322077053757946695212465733473725952056142789373018029173630120747345262,395289557171672594790091627620170794535949158164321674639681660525781481727690337474045069542629554845081089943381359,233962301564954217783582029248094807408,33331292224825972779056151749307329155245542625885299792247215087187312355853889709427,91603340165240792958030458460640502500861390068063138516837750,48253119771932689793712356887227880192376606221230673173789265200900078537521800481540003622722722573596177311123,308709173651618499494734087128587974886584573467526575421569920716311428974654671128366588802867050886248616033995393354103367061,233962301564917944105729211209777718678,48253064674209843800678290306799595847918279430364163352545337599433106206780196450041141719020659550208544318875,3238212052350341896520430613464439646222469971790755238958700085150551823647557716010718974066592147842281012468782310871,395289557171692752492771227858065447266056982390804131234639212833856551330812334920068848260570839927456220154275296,124841914806479771992930989596598770565261637422009480864933242212903368000870213355054561,26527433132853249227573396585011734350738677906092916686590969877774747432405881228411971302939411443221257405961279237105128,616831187663076020880689180799951930070663940604684184060820518804872271941778439021335014013144034483692771935567647329344543453357966736810948458293863935]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2819297788385664112123568006412225967116448351741144357330395278541476320078263385562851455204679056882680706413398992768961934806302546637791975302892196943377930174592340723702311435281479592047577972369780760878168946775537929907874657954375496160715295182897165988621653308766789974621975943981729011029991570107835047158082311081748965461366922470818530134366700921849783956872381645463987087329407419410213186516211376089964868812978785563375530521559783016059062330266140428785973297749778171735777837557583429476177751391048456630169645991969058616633542605719981148775897518845207427795373177252482098998839311699162270138832184045671355878384847242696226036160114765346227822008778090004980108679347540786248009461615344578011347512376036523297638844813803215481325106543978083622586233063135163247572619410614518636463070166965409438300785429650500711417683965048618775577066043052667095023548649604487311444743847367430909335074924394844709857475317068799874237882415208259449307551480706748299045963464196832060419677033122990208920495545139895878843698886747951527265587351383638700418245875881495077915643022126455389128498531278460589437484014404647118456989298989063476461696116383436161961027130227346521837435300438109139012547554388209697179186587834336455152481360029953464278474084319504171359531735761206020927333520267283145766762341872493721638369372098071348908247963794269808974135416461894639955658723459247246315274490681078933437313471358971338464016551078772951293950868965565719969411431503711665533824219088353387410019650634073331478035406233664609625555250761541317214906068046625208534721875402707230491837309550430020868121249292126312092380266098336057944127195811191437602595728295838831002955474369281937665816701340736982063415248401455430229152743884463450337273327235609986524990772942855987945216142643910932694362187071206581398019831550881340463771227073363726748328802868291196276668489881675378290639563065332112876115709427227625032065117279442802154453799937142818722289817323287292350960498226354862380632504413723852748115870510831841098036786109457451004965207596092242495940150624263792409888541466671782969375144164478669828330548942162734569229543902400764537209665191405751739011573260561954627823314519137432749411672544362329625857505101273343357042588789041710586580970992241532276200805676284357516284614312779269501815506502640331870081554785512057685801838212049930776686963294267753715297015836382991197791347955149976481984958902677423503142445519505956529350300057656238341343920403242894273962726890965405458320876083529256014000055467700535142725631574599420943624140457759224971662328659420116409669666018970078532714064866030981967664910504148731280520672594743372118438973835507654642067950600414524091910388379195589619530740640832141534141895440890064403025412472689295480350819157297449905865881702662130793175332495488275068608403813005827187855533853064660015622068770401614497625590035225848874902738742218077746200377243492422)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [233962301564917945434038899713799661259,960884718195807045282150650680127278264910087788766992,87771913553172130672018449271581651874895281227807558350493573476129798556426105985530767687616145169,362780526434674972785515562534836177124573514268651610295537280778892349024036,8017424710601948269446466558257549762249595065823601789878831808269687503974041428642762626896214135052872253828616476868676018607494905846042830708,3238212052350507028420781898613271149114128611692354191655225394545508598463865274512727719100808376382885001510277720063]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 17249803036407307504891382367794856677438253028298012823117845934812468856230924264075229596277037428599961875329126673186869125126389366371724336463623556511033262119262705433249385238572923565414445927039595202450807979690229481522767383202408051922772742699666959732616051953885642214990079062095239667440635378732943659966364814608495569708880643654147396903914090745411242509990065763611251009711381003450877994464018054178081124049050821106278099099079988754072942576759519382085395161305635090414203245181260261366184889575185500990534328705313851561280312548554670401484821470430549123887272303404780996977557984772614395457341769307037437262544745827719093347822705320389975126430903225282621922592486440127004201061740764304531391158694423311731231286397185660366199987896764365456498419796087959572784847328357525799223911169226300691518991447591813196461823979760027181749086497567400467970708425059034782925289980618696977987154959649584038298663757418028975267428864905494316944546156103202472913981110856402275402358554528885185727700295749745449843829482383898063194785928571447423086259540790812042518181317079509051965187776903649023399154309909338353170259984218940260547622720754503982099429059956050427744777302800179065056903423112019244390396867667721620974761503522316423076583273475891632698952595831348293144255159290322213299694577146668221210819205356391941851892691167120169489146687414486624607710950959972586626958967737953442150345854680916317004247405765328170020476867076880091584987375895003068858635677361527416465113287122776590431770845222481310739155190094675784945873293296529719634013652776358769726903076406331686423138573644971695970571519803837784867944477904996816154672448595657855735823121868785738495189707762696025071294825978984650457333886046396698563468561000935572634016781307942668659458290915985124070594236191046960589768795961176242237209016080038893199173225578769326424112675368142639354996180689482840234347005060856572575963591473429194023171320678323186510130384447484221199283053677040495591738234012524116828642111792407627689502648446725512705739700424523798385717638894756967517384113639695962611378779027089298537890068292648851528918332300976161044551975958037564697067143935758901151284292010687780958734333833845613205834525134569194645371778959007002826678810816574214952175387262106619151615637170581947116391857427431431083658562520427798445018902736779148926823593815779678395610173132147746243867036891365061525978922585445855698869255200502402688366528875895801975496313122079681181875264896947905442778742396938723071913050687193060136784958374634053351280727944724439548961122699468484235781730271879548504178749791431853240687473687671112140845595197789407031838048091018636709466589985833596895225242541378112776)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [87771913553179093379690554317822030443373720308164642673478817620965528192002863542651118673538951396,87771913553172130672018449271581584470087881368786585738455686681397832077726719456078272754046052701,719027515827586094465175136432796339978959924173099710369428985348460208962723606448958088631375318067620,15239491553525362792105833690991060860017289724366391707075839268827819860495799167397,211376461424530509313759705962148813286912476353878344861714874220572821916532132431800773,87771913553172130672174091027846684091621917078252222502513311522578670621885167757529095625026677226,2955883206665012981516589305609756418789275781352322977370140908161326448035419978165265403710413878315725148524782312337154381031935]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 13582969483463802309903571332132372343979211992804600569464024863828237356531782414950310509390440848643979824186100006885468095327448069582071588915429467997947595945812328898369508957952474612759726049365225434041573131919300963242163844263851691819877054596557427938455300791323317182442604212749302706375538307047697844475922185694588712316507095656865080943197431583586491828998634627795101610060841901146648935058014169088216114218818853584016381319475528424477636404704292158888043935550128207416730121079073625216283882068060320172071557768834487722076530428812334074760616343249405533273041103365402492484223439126930898199154257464049794514989496220919074801920831581403147975683647934037121479491331166777405719647160643422854285436349139309456696640165963899982798375446853100443063309230035636594085894288325608763732785816000233199664909766099751121303256873106629643798350895496187533381262224138598487842730400777409453874653416939473588487612527447382259205859733338946906472468009592423469799116064285955035931563395265374338957774170468156867954845857295150321262040011787423068879228607537492869833899120472066985611615472088901317016104283886884807508658088587685291826200591954846615487188829880057760596675694570100954031838318564327894033636889903782511645192704101632108340595436399786955554461836756305463234167869032963963682121606478487792321665609562541473540263423410876591797083983133252912284476223056967203010065025719574967217907356691320362072206941062449255748963231513709168015036241415423899416274503234306026415578586471216455034041719434504084502719392486308467486568519127359847429484933829071529324405230702720657974979321320380459899608199012477326512679176228522952398460630589231866507470437242520628919284021221170229212256778838097755459253861740386300519101031107410786737885852990688581995421730972023767567680528940497796349742266288670658237405175191657886121859600541694571347540102383104276451114918572357028504144036457398484376948679148026177352637317156004123134576647024399449794885447485953578315479551820060742414536194263195100147332358031310381009229492989867516458195962510856584589692561017235525460183755433521093967818171768237628696748758857451547709883028158303361037585057399635579402707761532008721924758024965846570263517922170561009662854002750966555028369527908614174507611355166689591136811993472665212287597231272971526921942859816798210070842491012007900339283100517880168329113945153567780687018317336956123695621025573050020743795104441233736523694924764090720166667783755913005701144179416534445674817667478911193523605652335030005192036158192610415649879558283582542377564088829671219637501648951185780645723505144988742154455707246612179427358206587230674654574387727041562536)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [10714344916158707357424127108347361385508774581150706266901328940600321298550624933603304779393583,2378997337304796908300427673635707740099462598766052360676719768970663477765057091,60127351070435823462024929870153958285534071915635075828504304179576498724635207790405478800425963982196379331150,40891804032532165068693313546398499,87771913553172130672018449271581584470087881368786582815452412019592401585950222090284442563863751463,87771913553172130672018449271581584470087881368786582815452412019591995670357054023512233442180967277,24214595228999786505974516971785049954182291219775525643562020902782872918458242620817923346598377503684660261131442860112123320758021119]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 7328657261962749141060394781157684363444611214344107294959790139301324473939569428385363869828738929703815116369759675878782075271010324897725269063764811262341805600190568726666617134640673409048844880421916498295176992701901647629904548237594696911485167877698233880768675332029470435034795999052836150102390404313792992752841087448233261784616429154060559855002830779672985426208309606455278745263215823439009330347219548939637159031579958735430597781786109742180250414013434615611655866225146286084471147952335727458699078404834045795931167101194214658434735853906658619687680360290667001369135959155256872144607566000321964830651851339308808628595988075747356308670893287700549227602988849795892906749432018569526855113552701586018328457301795585244084375802250360841917279866860388109108508979837719063194699032069204726132723032419413101900561239496526796911143129432968533100638136749514062191697618932010021179261879940354271738296364342004344962595292618341317939370389003770402663788592569515003531973536999223348479510188514397095713598783356363243573700800647283074615912785410426746889149497721310729097802465263131128089756793571048883138005827747057396382889818038560036807343932198667792542915073344886889667246484825074423750000773236037517821185704292892833484555991312997516777922697303899325340239106962189500623274857291005874183227319531140902221132336485212399356066128231851861658682962174231735065082613289940891226407733934053726067685819924299382518718504444486061900501221820686907948989689769496537719727559468128376228788390324491667229222952040849087875339695429147093528407123230458503668640081918885753498468472095353273167726907154649985144097668649845075244727203783879599780306502558490899035970197782053292203983351916268522420993393722510013792988897077606293255666750688681879440653009367643661923198544163063279454881994691616509763172972281223266833874289759140683924093834984686080830416093896931009516939140970692189942654545625264630536960421057985820063380637241305258265659759286865760667632330259100198861450642351141095136182124283171722999246295670256848947694006269611672366133589739905766542456102151962765931821259625033430602822849795824393156190943081234315399140242332660776976249791463216427066453076849807815873103124421321793419601353116308470563407648529445545562406449704295264921432038899334492041936541770937832760656756808544681375427736187318108451147916315783983652722234735561047634954405553994072890679761848917801340078886691632216295314673613824496579219791974241298797891976040143715681409562930916907768566599431339822881015253605375004538363972583106226517198493487432432648828963666211289734472817967893345656655933254029431190100151223481629225168696229186894442690438499965)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [362230531884890830047179770784114715657,10714344916158707357424127108347361385508774581150705910089405764110351033979132571229520683707577,20534602647482508782171907760407675077956224640122723041803297578446475766274543341412418990996008809513333160750361744937172367996726526,10714344916158707357424127108347361385508774581150705285657638541683213806618187000078931259927807,10714344916158707357424127108347361385508774581150705285657638541358437761431588914198596221512994,395289557171661395245093609202073392900880665909544159907799686598595600463041356953957282553648812489796397022948651,87771913561332210517392596529317367019492701160771520808669292410285252735742634438650553126099201410,87771913553172130672166680334135495855114808535211666475429458553160827732339956574128551478801051089,109646656924664631416529098261379118299713126498103424081127409284840252512720582878488163597131296225,87771913553172130672018449271581584470088684935900403201174178019535596084639796457812999197841010159,87771913553172130672018449271581584470087881417838416398327963571022320634528641480516455891548089841,157806137728218001292452087086998424679025766552515839832163625368853449533215195011738650945662416518690274664999059371780866219455899872767]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 279611179751197333091752671626046423813272821937648655834417233710882136503769693064613801882432229132563672665125834737991568388119070244638705011662498081116525010650057527106524862531241831672138731341963319214224641427149026397581407188051482496149365630604295892787440813336655123019551319770392290228706929114720439720361271346973317758031304268178866727283826753689969713924849435498183247633274478004495016214493342538733971595733225366835638699252722501706890860423239912569812374618933987887332074771570394791403284569233877228922463232552019887733868559785315953166606586784306859275193300859271220083346363161971234440667665864127304988254208873258639025082748646565885459894964883383283504792250264875480555931507242455690265978834502389437842972759907485117352609488887284395265246122196901896034744857352576536500976289311056516618718875118373436318408407966156961704999508163966781487314970643860491025461382275587256295370486272845130278670495326656894597866320661255888991840296016677106188283471899430340706966155939753729251867638044826324085539999347296641786964517889279443517224211253033448236580758740106141989430966355817250497230324218450156389939968899933616182329148583731150995518527191056278783784120505395811179064269897148813664337646403456133460561622289552072549360444165485497749377320099321496863701630994685649220703128168736313255218686226495335337774293735663848513840035732071036087018010217197745024925467038162176765172516938549248201893957355155603329594041878389767217120633069577178758692824978086944796437695532960715069011153747125135298596129030445386303072178400606244580498691851887549358782504019972349689325400614257885593749800589054348527069332210366934791829752238897911781989561117457287188318007629854679452981181315550938346987606082689881075505559289711444192395816317342436883771419101095143731379307916906300827027833179855740767781162801781359958799268613681890797859564626305184951953873531691562097897881080741755435819059939996095374321804255016649694087519600731839079948158201147260323718458541841837946888422045726512127043863497303856776122543839075493422267377418958911847061537278750206576121801175385527050157630155718308839394677479271527768464150388034801447977327597021168023843279163759043150911703778893223804201371138923827756785030413672378109714303855762631308292169543103965543049583010518506514897368543778149548704060016168782807846014836421309540130115396662242275011210350599344816841107839057134353596216314463329454529712605074306162652132432685345988964645408281495535342920984316499436184933249343801928894798367934755514890793444416827293754329162128758341999851314264071852550549072345433666095945513359001497004529001254494320199421)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1307903432148279706716812391155683762879489084613123203815629704755667462385830921577831706397,281815159004974888111431009471082802975,685912123497577030617463976590445953382750625649296854063515089932166907072193029315859683557584710522275934501351204,13364630300459275581077350427249839229243026060363548602150,4660951425692827993101586609834828939762128010333078682095370920842122746586467003978379828985867894643601192,367550364733101961323340660517142540073,523346077309943452685534624816406465502587003479654456978143312052826630211270182699370531544854127887185222744256301,29856905399157844589162622336020270,4337685633254643532393432171470080290151919680934413305138071774442905146758953426225513545453538032062337879697726222131,281811183622982011441178789212788633396,291109219538546920044649587671455075235643795043797347530167961003888281127225664184418432850618004142297118613830575718274281269,124841914806479773759939843677483367666205752984116537740843325817318381739095342694543175,826535263452120696571932365900081665328798908040362888049743807177361834358008485541722453137160176512840,4035078225666223844109562120735200330815191719570279476825201693413331762031949197806021291909121135483639437643669942089,826535263452120696571932365900081665328798908040362888049743807177361834358008485541722453137160176512842,38182514079275646919488197507766918674531463142549519477751992186314227619602491615032841011992981128340970778444,114988363820762837567218544295926673232,4660951429521017526051285576451718514674987802430349998470858075864954199061174090214689860799254616699154261,1742373338559485623957486653069833597136739,15239491553525362792105833690991060860017289593685333764142881143964990603895880822637,568963797081644042126658521708353142060806641886362143810470083110608027652980303276620997179534687186800,281815159173343197115643760352815230901,8478221253777206571797408487027185291957954196428688523345686152363829655884562136621620373073846,69453588510942876236164370325726701911719560777185723116624208214690071700796924381203592971527761890,2119506898693893990659014111204,1110982025422987486782715303197154022300198360974136200997329106505615587548895659918265111255771924410341,37682722322052994324849070873624440263264720755963747411143046246401234178266130908251745304185827773719458431635667986526197,568963797081644046603721138706631884175293461797981728688226797866104320839859898667909813366920442916863]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1411231313444138983497249331641476403484255735763037026722904275213974703447555237065526441372796357324002087235158642199855843074398255680817693612060024468222426534303847717674422314196815434146856888478615079801902629694722732242487784503915149398691263397816889363769218062697396043660133190077196531616938721823640021000060545567023458350873746948750187348324100804814250473480838305877974917595013975950309357649126599020672005060941249162473926417739783285667722890970541147308891135476465583301860812388229162818802791335196521466091436072594919542276686961242947599705143509606881449713972116488273541981728401921542849458499070496903463371820706409396921307545462627776896392004206489688692607949977848993169513700309113554033818081584764267023850123128962881337510339114690694676084970746868674520251842288123464388084612499852332292457157501095538460410910737387776392021875064200263437440723859620918296397353653317354967916617907929467222081063620838217897416662215089557277711674486268114582324833642400672241753632205256811332081924273793884602340514067204988963531473987242949161033622098865167435395784395978354006062069082941201277741776871481224482435777082742904643362158117013053150098441710127543349350809924753986868891650081895356452671742541895152678132151578613820755076327389715958754527218426487764595824346965109126460029473271183024863212430391086992009727554040385500413946444432152058552171389102028145717461961498139256253438257955704601140408464271558009994444227834000769041221109889929973612786813710685148368540124253522681881905850225860419142062416153006324575201790292154068976591349086479637352615043131777757733481111900161331667723647566378840094965908247398625413004771152993612378783530348676212528330279742282691535432048278172976806630121603189573723785792066796944481724653246556480985511164148589162601199425684196892973065547790476965791694953341791758233895474806909993468319992871381978319517647706904814920955648990728309413447433428755188046213815654992942793790458469469444711267857394014345285683777922235208972328696261691788788807777908571912822812266375840121898449319928883370727018030012996049014198283511217255881117876691846211260375924970127571010289041539524672597548431471231547394521440083300242859571047019954547299304141431243427131345881230904382089620768629619293237935728275763363301594739537685246195359756558115369477784594430285443731389337057864862162526254093362018972569807347887444917601400221378147336149395962633767731842190301757085865567420652571748769260877470238484988462290161945968603225776822422956462350389548945473152581052854109794465668582001549460336906101268614740106880889345973194769174744526853883520417781231210206211227288790023621506263287659528487574020899793491780954122980417488689707626497471222948544014942920330932627002701290641248598441826654025764156318833339327889850658108936)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [895967350459632627099759593030442485648581940771520700399658936092711546292672668770449758403378171457579,38182514079275646919488197507766918674531352660684784878377426969811815532833436386957315066954537643726623322214,7339764534965310481204712395276686087976036351367042287009645095786785230779544172796319165896872473221247079,29856974723799454148540271345184875,4660951425692827993101586609834828939762128010337498154113773511515404492246926212935347109294654029375320174,568963797081644042126719259766675794782584799448126401863725714536616687960553797011128878745667380555889,7798464258163324783526378704584260950445428573160903062479920049767709385745165377007019649382754324811198579,38182514079275646919488197507766918674531463142549515058623273744638984932886882391062994150843709979333815808116,38182514079275646919488197507766918674531463142549515058623273744638984921995188193601393488269914927396672352373,4660951425692827993101586609834828939762141496893251349929598845781126090439968712357541723823468414658261110,5070913132336810586925625684087,1047161334843505841025403342526128800245903731003982803125721157194595934548145202520505462904,1022713918216739103154261967927378937050597456833203846087807048825194411789806886933748002938,1022713919066656743503018436454643521285886978489256838173118089372862341050577511711026720891,1022704966094897219472045272292219644755752903753719923087679924340407374201931869344865202300,15239610127342152845645180694954384283001446604340974104772149893057543572533914644605,4660951425692827993101586609834828939762128010333078682095370920842095522003190205585514342979866973761024126,568963797081644042126658521708353142060806641886362143810470083110608028302017410593474450745846728339584,4660951425692827993101586609834828939762128010337497810813812596084820358542267550311522975991297593527349377,4660951425692827993101586609834828939762128010337497810813812596084820353889969565064318158733764627947171971,9559871195243699704436028150140806722382143681495282085882080752647696254572164130162124413777509462808047748,38182514079275647620501552104248885165191993224849049326618905081822244216503765941612183486279138461194196725893,15239491553525362980832045191490024343773658460984929571347010474549057929142088511622,568963797081644042126658521708353142060806641886901588234107982920510297267938735645351134715388104913031,4660951425692827993101586609834828939762141496893251349929598845781126089110010549826894390784399253331619976,4660951425692827993101586609834828939762128013628909199411713065863454113791131707964834811816698969357136009,15239610127342152845645180694954384283001446604340974104772149893057543572533914644619,55317535860915013011246148602192300497691837519899085485893492151654774278321848024259980519048873418752096579724,4660951425692827993101586609834828939762128010337497810813812596084820359872144583203756440254462711249875086,38182514079275646919488197507766918674531352660684784878377426969811815532834766263990207299680895017098944819343,38182514079275646919488197507766918674531463142549515058623273744638984883878245943034703399344420659655732211856,4660951425692827993101586609834828939762128010335890872769553605809278396450575424816317626451081112733200529,568963797081644042126658521708353142060806641886362143810470083110607363525780054392762891229000248701074,4660951425692827993101586609834828939762128010337497810813812596084820355883730429103277361407779429362544787,568963797081644042126658521708353142060806642288685139156163260249468286809061088852186323454938746826900,16554922244295291324138305358372482994314990328924783206154412246724511021654790534373858945282198,135617923025267026527340992068033197690231740294703807379152263415500877284355255910302135618223222935,15239550841792463339753123826610059834792625730108825296803361690774531521011538997400,4660951425692827993101586609834828939762128010337497810813812596084820349902042139267053004099336305327059097,69453588510942876236164370325726701911719560777143816383114023817212812851156445394388541489396428954,4660951425692827993101586609834828939762128010333078682095370920842084629644216437288290903491600153703461019,4660951425692827993101586609834828939762128010335890872769553605809278393126612959804194292720781753613136029,568963797081644042126658521708353142060806642288685139156163260249468286809061088852924229246684147855518,4660951425692827993101586609834828939762141496893251349929598845781126085786778251560501779283570249856823455,127620492198068284896796341233463505056,38182514079275646919488197507766918674531352687648024161580753435553416100172298491353875470656025217846304944289,3792992299595484417156695731193407317019537144058918364212945056784972928338277500240444840177848022630100916090093809826,360143129065030090956062719480425906320817681219044499585469879849549407812078199269444309946022019468140488839289459475973517475,10055266896298256090969246415637139025408361703071901566448220246036448819350849649141136240145827616640217252,568963797081644042126658521708353142060806641886362143810470083110608028139777946850699343132530388873381,135618089907402352057343390823629217060377223702913762251333328338480713073523899113286674245579452582,630508459619714241697398621587967445123352983464377982211566794019756827100162307302983315950740701732949687718654119,55317535860915013011246148602192300497691837519899085485893492151654774278321848754446539336947264459114813698217,4660951425692827993101586609834828939762141496893251595134878637430275183918621433468482726998105315942183082,568963797081644042126658521708353142060806641886362143810470083110610686108971873108366804793655247876267,4660951425692827993101586609834828939762141496893251349929598845781126084457793694218102704396978585954529453,568963797081644042126658521708353142060806641886705428804877149146640428686204219239896666924425192517806,4660951425692827993101586609834828939762141496893251349929598845781126086451635687895476808936623152746836143,2308641085631177171886985717294269946146998,38182514079275646919488197507766918674531352660684784878377426969811815532828784088972067861399374319015642116287,4660951425692827993101586609834828939762128010337498154113773511515404492246926044575501766482936643094425928,4660951425692827993101586609834828939762128010337498154113773511515404492246926034671981452199894443901432139,81849756695105984045318501778322664595747835588965,1633829188361797480519763701301184268647724027599673003917412176652368470347964794567175287142,4660951425692827993101586609834828939762141496893251349929598845781126084457712564579688097715282796949385576,38182514079275646919561532793057845704211056766419869847782313230721480549371848907645297614460483456049577308521,395347051532671798252952223277860318753064934259829603486172628240848531239275,1247685749443153318033862816627761932078007924350651385395146710468724065674123272057848198449292126990700,812930679562905320652011979521542531252459654944401091852114342259,312791155575956683611745645769307106068477923931013280114307254764440778831422406049430630794809238106592176488165805,568963797081644049090337409687509678031365076427874258267718818836766774324654218847290642902354535494069,4660951425692828050148044060160079282432942706097145923729152563910793415267567360797005684687985291166855612,568963797081644049090883837188304142650216724848969662842360155869599328271476637885277942940413997461999,18172376793521290505122862014191737192814409602623626156785801734158335680582890315219021297708855144221788782507006430428721303643075071]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 32408070541800665407562874103570579126598024033168349700747657445120356821685149250123862791438126860551523400837549948951999152141153397728650851851187132584488083128887526298492341644380206963860426300486804762884153779852454546356690446279331699027168304083922511122578461865011602538072353059863865182606296228424938680459716154411597175840765623346835643849804628561171103952384767646298746077760216960441276478212467636363898443624438347146417364304764716524399951152142829249973773726224434834992612622085548560209420014523491625257560196108608214901987912734766559177294824374356867097712149321984172830784055014503826698622035682391437093875624597326655617653150401070292845760207604061570774451661309628683044123210968524941768767664010802300413914515657584452926898187948457779264420274508311907948829625784771394112177832711047132423118457127692877106605882986340071894455086465929214314548297171532186574472616167110095731139986432256785200651135191501444627377223246369300617439484844577854383901203237831013335234315897821617128245254546040979705512032549378929754499190752907441852992602850358639408535092803624520066442228109125110482080257113355005456936983078841810637666041532265106928639397332071343397445908269700535772474986090820197186303771324459359447275717509228758652440490699363398137811293423736293550110850007616414738958379489834570990192315692215837611870608625222052437454818198091328434971538254100828988924531737253613878995573093729075639174936821609212126807553819836636680846060964293536734759006800535938460151674924592265493401535893627035756509453425653311055602507557976750990371297356459401796965619330706025358555774125245995886405446820771332930876799537341339838240319857156606381852994992282902278278646017895660286694441324864871919539310771343179437619913942698190881520795690339574790951010739839476968659681910560754744759817147158959503058727175682500706561700994532803067547467601827745207870517503776052683410753896595886545429667249163581745035604313180863759135379842524859032478643000229739886484343755720867931855535728420436627096820199811285863581560152658502103380819485230971347814892861930888648688965586929821114275707180516542992077870579328975135562038442302719811444875778321923391311262682628918736491295398552065971780751811138488884519034952811841823024971712398298377055698748847971540731399674760832385371390642904216571191774207487593109779590446118010872936737780584911890351222432528094110428493208456922845104300312551627870815170158882247769096018620948852441141921260027326044226688801057214499953075329192299348791880506970441175765190111401403555940491868905152956310759042423328421529102011354237101677605861951634993525670564878391854367167120975281691373788620032913763499790998665750522853195464451055807044848742462508013790843383230703867492055370263606736400901980228186586285675740487664209840424829750434452300140538740159597093098358550208730654035507005444183180017461751631765514449567360509138490033067428138179848027161095067604681342910022733167485719546831559624168516907164493860893156342290572117892817856948093659772106529595366376551039198515045718235011712027341)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [4227335508718557232882576425868856015191150518263980620334564812763853062201016271617273126577031871699612728744859416091297414566509186611028167805637908090623795855995499,568963797081644050084983793575138931443151420680587982074307693180678390381217085672784057639301260882550,4660951425692828058296187419122397689020424281739158997488480496434694992777351199608389647961527364605817463,4660951425692828058296187419122397689572604445857852232245792750474951809450250451196431341916799109370589816,568963797548903444365712663572153814827987371162703201945889932117761999082013538119490161551851143672441,568963797081644049588207073598090784940403647063624209103751864443559987874243831688298379530727208366714,38182514110636175573412134427142663380968724976017144892621371665379862691685107180641638671321773980519103574651,69453588510942877207639623239152701592181569686604012532420700315984322085944981180095006815390118524,4660951425692828058303648239017815608988487252393771382080971968824789763701505493942827769222296810754781822,4660951425692828054222115405745022634429499443621923733111091279747292078953370621406504829169373611707970175,568963797081644049587660571990359208371787060889123713783448003459090444640737711154287077425574551073408,568963797081644049588207073599900478100431028673306392572669478851057591374738746974334167253706390745729,4337685633254643532393432705474990397738529459697671686737692593754337205224201830805921119501995071888926607905606709890,38182514079275646919500421713767811121624549508282194833324335769344842871557425818397418868508272538948370281091,568963797081644050085894560425169751161778622058142230019256512867641017543497949304679667277439210467972,63734712477577798431959816463072301898864234612430351374867658242461507602565074978247989875893451791642140979845,69453588510942876782680803064774467328549277519907420312700662047059814553408602856105883642007499399,568963797081644050085894560425169751229183427650097859512535928805680904790849662351932489893977534870152,4660951425692828054226592346930384716598663582086134134937432444588133176124581811372706212713548198134788746,38182514090475191917535141569353656647984464361968406672237486637478815919116759342697981877651286492621874246284,38182514079275647453562367337450681872978775620472461196809527531913825901809346889179469666631516476276157297293,4660951425692828054226592346930384716598663582087138397655308351947681701231637734784441775885184578843947662,312791155429172772188414480494277175026418274617738027296448818569852630634831197200427408905773865040731436251984527,568963797081644050085530310007877427028386028542691049360809748632027296392786972259795944470276246450832,69453588510942876782680803064774399923741877660886439663295707194797820608290618098761094735325147793,35534320707620386388308920870453869800001558526157109323720901644202151770188558217964169341718850523934602017384427337921170,171958756209758960140475372562443838933581078124495985463672725059744827911505058370629087714108924383323697506152801762782851731,5986814225425523735344783554846336442136305129496623213960215268575720902087277629181510176480284008015755799159929018928531401405851745841102756229743560995483,1034939117892725424263221285865374911649641403586585355194982525617390487530022281011548762780,38182514079275647453562367337450681868455315756450401517266234330877853949726622063443564855103048565566883345053,4660951425692827993101586609834828939762128010335890872769553605809278397779803420601233499354888173013545666,4660951425692827993101586609834828939762128010335890872769553605809278397779722290962818892673192384008401603,281815889340080464324028177186423059140,568963797548903444365712663572153814827987370158268832588015080871930670506001434442201530421354633999077,4660951425692827993101586609834828939762128010335890872769553605809278391797384964019278419816974693332792091,4660951425692827993101586609834828939762128010337498154098807003150856388284763653019241374983316065268904779,38182514079275647420187569403863225421246459442165610570663493656514693683591264799747439274889775799198027985749,38182514079275646919488197507766918674531352687648024161580753435553416100171633877355983012719573314316164772694,4660951429520617016251379688534971074946859409162541153959129798561632876637257105977165319434086022754972533,568963797081644042127204934404045324450749692332526701081604481797536948273083481256403481904130539238266,160190797707605215301508561628316054397,251162320174259179249814422862864730303371909843170320030285055103155264054323885449425797,8478221264719350075082127875243614753069829306451859066732105570283569514928495254034549433283463,4660951425692827993110538671027569055689826265432113018486209501503224427897881771084431433556823170837754760,29171657008014243623360894919342176001517384828022663168954463195600457062470161864191281877884833838708726332038242262692745,38182514110632894597070178895075480544708175258952823840459496239767976866558587164592810919900718590769619907466,14185323849531036181217417391400281761836538441134814983646556617907186924822761797672455110767519,25802790698522205193017618112370412927684559363935995983810886326275822030769489458085,63885019202873956626652175880908992370921265073200006955339744804835116815803558987964011678814228575852446200742,2562385146628543877446586595461904067765041695184645814621989383860051764458345975404425901363064263065038193225675944917,38182514110635902467477313016208920106666507007533498147933925089231522835157832456974809747376514702301118706646,38182514110635902333957751418386824432186399375763473512274570599836337972328950403369846464343854861722153235415,7780116269235871470828270736044685605185589092487317140315257647031891783648556902018963291466350862624994264,63734712477580259456160199323423430847713357147438037229243914769743778189309887312038759054960642102737001100249,4697654129345215404039612298119868492136751930106287568842282730180937510062514657064975096634351341671658458,4337685633254698587559760931159954794773536670116687225493174879649550188567037360268368452479899656084661994889070883803,63734749180280083687368168801928208262860282230247247247236234176878806487492868149251719877271679518360433963996,573444107586085860275020107936731839235093747281880056702828012230774043401741087986360407943246499656669,38182514110635355521276555665405798017347252729041251924012256886096213185659797208569532803773238995924845442014,4697654129345215379595180582106035456915403669193749636224662006189702502428829264812399499474310867470889951,4660951429520783902469231726911458368869170331495366940250252024069739726552359035341540268050843347129054176,4697654129345215379595180582217213050913373871682321847777821778533365192264398629746063925259975189428548577,38182514128554680623901168477435702092519933265850044631299272372348881091083729853539763127578907811822916711395,38182514110635082114935957788915184743851230267751466073737985645172678308351546670995146698372646044280769590244,4660951431708335000429169665013878293896726168890805474133753687789952079113074083365220593319203827731248101,69453588510942876236179195333197898707025183669002561895521416070354334745326844962289011984311628774,568963797081644042126658521708353142060806641886362143810470083110610686108971873107628899001909846848487,2308641082385991632884276460399688366175210,334985658515622562122384465880194233324,38182514110633988322687344949105509992463318989506510003476158084375221829108113578022916704949503258372285248497,312791155594315872084196936149765817652230273624969480572863821171327142087287572034107632799460262257148370683540472,36197091439408227450881146791430118277861060617908608538233279387765963982175596527408447139532757161297775275636416148157439]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 5261117284572234959514012859872748173852850676259872347846675946751970870283460507712439884140834106146425394075795394391481175063174101539079596499166985096006763879282389489029503723138821055087088217832309217353810251166836554028328570319372170706701593239281431593438197814714260234026237781174164112237855509876218743692277488803747111599066825985822278727798131730153678690052505856802580900254938448722441824387838024023875176441783452467279510657504253795996651488506510133796993786011500345392937281390089492715540788619061734661490156614053954173785819516192608041218885406321241218680999492906154783450509372954764737252744009111080229305178450538488903719543530189595907543614389097751438644347017422651186037679480988080109014523803514243585970098703699878007066786635977176302629085741160749337743106502191744397960509474537798893036158572918836858589797740190595859757949910412637958408122924705733971920941216716783498596907515407715618820838710537122236661375756884441678646344656175225791242687933018210517799476868023707501481106011974781325449472804732701045561207098019596973713417124185816803853376817065736914279408963980121563596189838563199914044731805577785801292060726113362999126683415014559580398028339646422996096546549915534472783519549950155689037221130569321639136664231825654394717352544265158815498371248017364064482494537416685776077642060331177120939930997391670135882412875287872238835308042594189941238509482633067384185477057250418035198144003312881640386293807016063699141772108570789146726010207235536411358062684952748600721961653311506905928226292207324792223713743635758580211713132052405356281127853495138664516036210520491942619945778840767196245877958726018286135295720831929610217399833979464385493915012251212811073164058527285029259462396797669354876273460171545555619833215504151464427768011214501389467925611958454333981757055216948830642473597209629113328287627353864565224319479700172125857532491528555821999265159176213762387865510006028038956595122809546819074504113210660068678417491593596083488811619365556869320274390529374698094381555576798096425321000295788163601646381869973608028788091536977320587628096424717877405962808540573625883408119417801258149550053017051917870306166465102774746925093807501893539471304912444583221930550248486200002380859239568364840503588984310950195740283677691135972264128775071943692566392347936751685251866795214967775299721563048800255473473105606092128299647884141982317014888450719035956305503830359308676313836651851559318710094867232486918707727565444538665277230403562215816203113117845218877504299919186100283634634141778094160477663450576481346401442582342581128989357676178219497229982177723281462895883912683517171532325138930336952855590891406623247720974482265562204540174596909879886807321290033385665267973743757542468462976317725818139135967952277035413439299121719043736860667747487091694775981951451272614846367207968262251040303351326604678513378981506114466050690632582883031873387984730114471533944730413366986331646406374642836787042498426709295215393141882575757541846032278501789666638940990146375260217508488292053441358956326844459272834272443013111269308)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [4660951428426991653860370503090930900471596304696363424510682809587846426904934539557944228826209878131454986,568963797081644049587660571990359208304382254493699062160673449750069511222804696845932757917639809020940,291106575314671759050253744169932067222864841976898616511349428272562775214357316297202909086667173018343104608575321704335783101,2085285907271750385872164712165502770532460326812729870760914601613412626982926209198802528929832151744417152760354930993505453061324,309096315544611702521157853354286463350759292294937661592606298312451168177669079452208351841400129987345747590788302,1034939117892725418835467102866178251169751481304339674572951994415489048180448030640620811546,4660951429520917401658976783858319679984261714152010451340809064223797502773896573877491526537607341028783427,568963797081644052571599975624071590039903477427201468494277495864945623763990873003655944109472379680115,8478221253777206571797408487027185294770340997123934544989051155180227294945197505389397738108314,113403480280130879915769024825144637678048516140748178065020953131683960325699644152100282,2384667895700191233506266889624557038575855231461953569097858975488450919634532963115036567614358195387721261463836495037008948868541,8478221253777206697796389907373860797559834790824623481788164977601908685952207147801506264233407,69453588510942876236216248801753839889557913850285079972232509449283476538907628416138852465360614878,308711156819524871593291470548958669093031651918636153080201629853700463965429258341561917435932163258907292866915292890542487017,568963797081644042127083510183967456375258430261535399077771543438046976348555152479154069758657771451899,2562385146628543877443578625007800922015251377763302061798865781417969000677270572474614900056579861444419432908452902399]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 42040689450383898946546591198080371322351515853964937290420383448358414210103339897871665050756093445813219956425914321503424791075748085923255803045011066235814595218523919813495867769044482281491608192449336469959402720107098342192253686113255112749507618143137253537163633619334268182284932153347212135448477379005399333700548000523785149240040308277765274305006113869248284237372534407670550273001567840701234239087415911368791783224138668895586680117823004778650053665092474785033365794450046080290764717903785459307358117920492814586626699214618173600482708410554772933041451993107149599448225668585887932173731358882877255222441126010430285020395681016792994649076313325663277329171109110111902015080618215835395777859283121546325507587386833028568504434052122825568641400120305939496391678197061833334726623911531598400377612644530274723613694218005704996595270669809868475689539105220753519440353635756535574159600485519319060823992685122072198084547382633685982994371925903185493264846311325889421806424435135681292496609907107540469425034390352670573474045087261505544594280564189644547173787663428041039944088915532651321432130101763236202533557590945585526413788672707056865980050232584342805346219057071958639891342121166458496470830283782418723499983094601221884432001576514574604791073503211425236033217164930117471564997086181020061490639273464290080739127502818665984666460368384031255121012251375242594849557731116825566285487621409952227417233705210095626392986850174155473746572126682474916482846796476575236608770956363706357067806551015508840131186998059699017312240567442072711509002583223830915947298044990587321933415165868675991244277023830356238210363609129277486450184126461097170768100558992239755230213198736943966116930876092778203744460217917168389428178473887566485099505913911520723999194987233738275340703751764308184167796082255294917965635216061336763959289389168563466489672344814035999407452751574110371125467289040641531819789997340720924181196339293401543490676419010918000181430383258762390495969351958915657905523550325154426600676791080592808646689841950868674505101525463547119609583834917423996808978494929261386454180438507973841343296413407138423253455793772327178086313832363654587621486825445089363847848926043025960566619535593581522407757128354429125388136679261569641344758591906844415021169310237355486685322070234741681340383578901716758770092459348272600552042216378551381779360279442881512166153199350860442791298074945728480562475834865582056994616056061055661835861103499608277010013970794617865341539574619937899607257300482571771124080320030669501646018558703211526513391436129203941413312430733165431407044212341940730498054025765173117181031565884942275157395450132127432271405615812111732184309542955459145560060224243219612139810077388648920980715880217771010289355774334756444715663175129643362337427009588469)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [8478221253777206571803741308807841783393300030552377301866146528381383022301995809341895484749323,8478221260740278516580778305732826902418556705921549258643560795879544746680784551862981126895119,44461290195755197091704409145062943,69453588510942877754185731320564236807564728159661090468597962090323011363585253844426903494871594751,4605860424542987138305438155064751157655789836410732370417842958388528798959447234978622533450779262443861869,38182514110634261729027950782767779820848551557263204811913466717722810529479417486019099834958779845369546258331,69453588510942876236179195333197898707023375569451652601225671799395939334647124411318936008252307356,38182514079275646919488197507766918674531463142549515058623273744638984916550005465430043097383546297816461719457,8478221260739914243902454727473158577796893574493660913528348366922275011907472986500932089001890,69453588567981377486048909127460115069312152162252077876597132239690570693046398476317471115592185765,949721224271989559229462927654765576647484577242666251781404755038412421537420378906102685627721999038374,244593529838366210039130699776166115239,7798464258163324783526876938587520768459550146599806163766601128386560796941163541149884392062580861196941224,568963797081644049588207073599900478100422800547452141300914120463968082498024163357359779992698519402410,18824324462786328761422470980057003,3644632099623214617723770681261,34401264526974030852446775298766766,951960969014077732364059900461945916802420477510881695795533828373978901637842209647099268678219848595375,34400779250851853524535127854823344,568963797548903444366623497135616586297224048970036761957901586738480575761344277346485822673775962994609,65538393181152750826152888050720929133738253993462277356827645188947969291777099336892877973732498188255946192818,536890516939954054914221466606433390915582839372210001708789532195972509343253261186996850135624367339104943093168051,4991675296939655280671157696436,38182514090475191917531064513461569217092074538298099034990343097954579262529182419015411756094777744009254254518,254547866806943696446815584335095173856088246747637733240543539435642485948976984658443666775086211624513358760336770992093378489,83729506803739328220807107952784180177466107784052873176739365811319145692458720188609514007735589326147650336700,2532098546349159104661822174135185983298572637218746204677729575295217258566545729454434211921269831079027041986943662013,4660951425692828058296187419122397689020424281738355405854733648040716584261536056389874039161347318632003518,3742610218737411189821577412826784829123158881010626214342526926829133987859412929,4599945386497900229997145524482392035507451499650743704170314866353053016876605585073140808345789458677765222224965515202,15578128661938108499887153810421701,69453588567981377486115622559190955860989011258534145838869540690752873512564917243279126452974499796,38182514110635082114935957788975893146733505211043727557587892070053323212884459832313794787086590256738566518742,949721224271899928152591765449140929715825822578324963443647796616559434290848123486088516663183061137367,38182514079275646919488197507766918674531463142549517870813947927323952077640399111561434386860746034195361544152,8478221264718864407859071442975884887593123426725198465022342535403256561826060527963248131160025,68544527687098608882677472725114768572295320702474181564309714469886025392381702121324787683152641889239688132570,8478221253777206697796389907373860797559491499849385537585133905985437124175258746079262269355996,69453588510942876236164370326168454152393369390338607383854753025237934516314906309660494980624529373,8478221256761328352624161590230100592622473985236018817578727830920276143028354601142409458989022,69453588559833233580792499601539549572137590091357399099594844494072161336810295019589791050339825631,69453588567981377486174908108880461744817754042846466138582688638195433979628865806701828426730420192,8478221256761571208496721060422836450874813515186234901837338297635754693259899894244888797100001,8478221256761449791690956952355903984505637045254569751409897538915676454984291212727063471568866,8478221255766681879810922783984334181098523565444404634557332495631674044682550848288304970971108,8478221253777206571797408487161989966025787908584704867987446344293576432578549088442539690801126,568963797548948260651104541203484084258988376601516828611616050869058496902711323696678948355607187535847,68544527687098608882677476207288138412357160550981501663395606332880940490969637817112595305758750437946821818345,8478221253777206571799218180322017347635470092053622482394943947794071347864584876165518873180139,676028851320983259177579759815190556361781440052755076589858624275878050366026414282643023198607438626956852982822892,4660951427880178972670586372287739995641602794180121160154252812311047020286378568395542539408993283972642797,69453588510942877207639623239152634187375977780014376560713205743564179603041827803072042186940987374,7780116269235571097651344783023177121267667753420358338899531623460743470716869174117054510346864415180175343,69453588510942876539847191536558266058809541140549337086492769908824328527941797458300671509301147632,68544527687098608882677475212338049471436494190520768361382345742544736734882120126028060577564287553913787365361,8478221253777206571797408487094590099357813217409337928284203531517356059214628253777086046648306,69453588510942877268348026121206667653610166606435315562808647496515160741275234414880452650507286515,68544527687098608882677476206984507469622356124812250437937944831404833111019517804963817313312528566099944519668,7780116269235571097651343811629444554087929235099759664527809136082617472691678338271112234321513543815510005,2562385146778979052109177481582534571313613060712089829642899531086668860633205474964185837977714590169960695874088712182,522114764616317324754614865351865112993702253465760812538943870783233568699430620314443915588341076380820499421313015,8385599903856949976716600527989195506789560159817134065373259032144902638015965223172966657425177963162351608,69453588510942877207639623239152701592181569735643869840129143783451426954754875055894658725265389561,69453588510942876236179195333197898707024179161085399449619650207911754477865640020119116054226122747,68544527687103256957353853980836962988774645271943296380548291149122345710729981704086913751829810726825986471933,171958756229932787313029341436906892700811870891465971025021272908629150988752015024960944186934833896988792150941789951369525246,4660951427059959950870988050417402558212656248212691095645301777489666579411683944908953261897736504983271423]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 10922508502602890802822877303072969360153118346504871567680138431585485535643910825127760594826697661005429786841289595434791528017874478618385928326779145554111176384492274683755753568446095574166436133479216422505500235153733496254170241538961816726864569884668088632555368013834973606031413158812207305603329808997646191175054443126278099407325664838455290127897756792066838660204825696972283868032484491220194800979028172073116996940404650577720949809087574343247621606219840569754242839648811955682814589164984799797915616470170200596619929035405211469689936595633342346288860638173653808209539132544230085469159587831243938660985620931496328255275350918003636480000858553437826289419183565250672385125392946173252651296245057447270994280502384721378140180276141524799548725881073269507547143878110483952052811888768881377151350065704121557204238431951802787097125728656755071570278267411767773214860247930677511450146919213593670279337119795171031381028035077883955230792601361762628279836204623562593956888712720479139625198701278783858194310039284120241597929326283721933530355436355175452367904075333906447200809839892069548162288070087146988464076459405009122914430065024895501891612024027050163460634744085660991697799562748475448385315901535147211641177070409733242974273533599133630609541730294934949524616788936815343053995879276853357364917502171961140101394846403857948406687397565564498415286781102061758707520406171364390062345500249624252188941690123361705278603106238301121481186939870321071002856518671776098467586758776316456845495493608195513297594361236791698685139277035063264561832027649604013488541623661561610633106047284014890652487389900910444695012687831292947288963186578525606151107262261284951943016409897304733382790420771898196782729508331516443879332265172962168870908104151736488288931558228402688204609550282291820862160973012511801907082213212860869028116705225122827793582735870133812213032695693230310502771509049638055535428353586410630777994059541321188950777481795117627058523664410227407840836413585073054331444264329877607402576977991834716694783924332717529558086729483404459049504437169873169805977430586477020481088435335879069863101487710947547516034516738188368757680734086834727405682843834204486480481627982538654104071481148372313709052783445487481777635117902169708933401197556633037074954501522913556175794322244289998914151593805626076120517822048974631195109323320580785085945408933847854668083970323247226100399557995247518065897745322721088910614435878468223009083025519129197959047073688341503434230412251143608997856677172121756601464587617077540868259595518407983428157293997984053004534900276080928497774158157741931081366081332475214956337329266366659748997222523695000750561093843951349021823374410053663229035638403030165671501857386274886061763620154085581551924977217372601210294812013556695579670683966047466001304905861586287763972536521742613362232214883131474016205739428933537969449169106112547119212596324564632390392792084265615880871126251541578655063467897652391183072999193650161708216952027260235664600192281145143297987187486638200286576228327958377409468396)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [4660951425692828078674505325584261250843902738241426012561710169607456086285681185646137755588713675564890119,5618992085330192524718148926073723618241964626454103743441447971659678625287140184996958375515171127058103975397057214472,63885019202875323758544745708307960335009990215235758542648384952568789287843838032925649163356859716371050772492,568963797248530267440306180737536224861351945088222370289478437039339053258689544698273026882172222552078,171958756179494520633106055407964123769396346543704622778208890547803833922907088545065656897449415874180671711259651919581395021,13782378699525504341872247669486135144513758952898488595166400043595006842034530564175,1219714246018202229729629563685853868112079,8478221253777206571805550560202174848947136618168375994629384943832971841956773123441403002730811,395347051532671798252952223277860318753073574241802205439346502986740353481022,7780116269236138469207760303362662801011864953610878736888727591420001884561637860801464344490366007628642630,4660951427059959950863029907218878609195568292252446940146822752455588521371768326534038741275403006051989831,36031625724948559882923540068437659363927064851394462567551037724400891856807503939381223323580246386079679944024008941484361,2562385145275783349763389761691921935593920802130845037636250004805803910834395165341816292991202118059499499596992854359,8478221253777206571797408487027185291957954196433438492957104666902224637339758480447082453907858,2562385147680782701196418086301395959356015911996938927530447239404550520232163157685905962181261764326571553021019404732,4660951427059959950864025525107672782669891314955447714733741457870158330566816831219253159841839399309523399,287035627364597388794273157880203089423234535556655259786419413651141051646203177016760478519392769106357843446297461237739534812,69453588510942876236164370325726701911719560777206673377130630947333897498501711878778461688321653214,4660951427333366291460906215610577300493198427650711197086658200381470611527839296763601850023807513570425315,171958756401416475294420045321818542689098914880545155493653255771697264923081691104281072978608347152544866009785961493383199231]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 87359741171833861846342257227419978551092167808252326744264286953214317681119172394692769969200865525567913971592521478561297824345095411606877032505249100953055152667635531436952706330398191713793269302880981362339861908370361882814575640867319561526678519576044529528976582222116735479545074193823167077176676157277227015677071304250072968870583370908477615231660815123345294268354815284141456648056983605652203621047677922169368711126646171792937383174463039097992249904575677794187802946209195575207082362983591564875199054550931696670590088208927383717838816285857153919523906260884103427320179038653561596572784385481677037431354907647112284631210421724944697382202377601799230582336679087962702680895343199265883952428042574759026830193614483266541026848211740009130211927389304822184389221161517989301110270827943081620722699519868681282244272980678293659399019797499640925960799268366688765539415035342268409564102446915598166599557242767623116684595076389195088251364010130385027850133894513818502208298052575925209792218167568775302987466057120955200615019139994810326921168209909804444025039862714525332864953951621328992701282862996365070110844844721008080581272770925919842515885377111017584751227447805690506500040321128465176598644489844444037871362279526054641390500097179314519975847544841457736707416817206393441238053111611788228229341731818231756727286499616989899895586107380229243768803116133338893183290067382471750886598449157201706170645416731769739460975132993998063689627276594285708015392451601730723471376044859099477613082325868580008399525648593107091237705701077038400619132300221326349515549410889779150859845298035570735936702530648273915266991255944413967364036728983058651868496868261517230748771305481263397171123745077604193596867625752193159227580314661654399727260825468190390115007106549871373394657073280203016084222612016032754130589778953821029725742956194013660360403489916402581883273448783308830430926633429760019632247306243318109597539267586210507990910553383280662376145239546015364265290566420194440346211675289086106654172289548037235678667522214992043435646690177937497573209650518802358449036163592637973492032848579717243367581604974734562578331672163015524113994435079751100065177427186131622121551734435101358051737507366251221162639838600353806731774506801182129974272334757404828797305327910487400216641802401953304913897593517207390708495494048880651230256606031819870447155111671207983307299557742958370888180434331201752481601464034795303698505309076871904309366692196068661215328824272541831696032037634652353969034140650672281526557752187826755562618671429554815975802463213908258256838380764805874108460545966240290443938779576219381210833507147975105085562398435634353007424013608225169967077413413481895880454859202346987831366742778940823201886901706284865695092040443442248480548906429250573451848707485261217624644569429969220727799965398945637757673936299786795209375679112752440771816121596409431123913813407997489056539836120727868522)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [126335341539639332470259196862983484446375879592130907227536270154667937768756208090594094]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 303 s21 14848 (Replay.Compact.unpack 303 14848 10677107907687842126370035495002685146836606918888685647443404125043948681182336128882500037780683443171615197432960210319975887837476493036131903391107378534070587885082302174346290564260921842689855338971510875334200871736880101942512705101270023711997880823727953862253744067176859493180164298854279472262467502601172147808454521720907730403574767342589261575873345615896030949444826962601532646968064605117461361095488033944960715948421160024655138878576604813968527872581724480988776035158336085847506978335712689219943087291667166229759882137503076607831632481895350906209685971770694300908880411073541174280050520129545850282177733801187636465119088052411957614858668813126846194027940973803776958177668326512222144090520070719395527031781699572864187672744434204562315099056270859641279779492486259065033923724072197318154146113343314652760411218961893434950534610374204428043017050371769651877486492076020426925499604776803752440236452012464006119420446482516123191219011663869408933649540705049897978518625130905631985693427262477008098190924738792980955565507355934388092533249963528299201725554937423883973573342724814705699319778854388023937260640401002752832043164570539278168513347672557807151670897963556611755016895559324672888794058909972825217472457501998367218456891910449577879386457821571636085898631454655710067019358185720948733607759535141228798087891712558664633702106097290371485721399946534926821902134086899055203592587348738955338043711558773998387439658100295311272734576290980744503102787756407634024577864031163279429995886912600533953071383220887442151922122137511395583263460871032397089527853)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525340634699973512212142044922878764097217330795311010917605167396618248 := by
  have h := step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))) 15150
  rw [show get s22 15150 = 32566525340634699973512212142044922878764097217330795311010917605167396618248 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525340634699973512212142044922878764097217330795311010917605167396618248)
    (b1 : f 1 = true)
    (b8 : f 8 = false)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b39 : f 39 = false)
    (b48 : f 48 = true)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b96 : f 96 = false)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525340634699973512212142044922878764097217330795311010917605167396618248 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525340634699973512212142044922878764097217330795311010917605167396618248 : Nat).testBit z.val → z.val=3 ∨ z.val=16 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=72 ∨ z.val=78 ∨ z.val=97 ∨ z.val=99 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=192 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b9,b13,b20,b22,b36,b39,b48,b49,b61,b63,b65,b76,b77,b84,b86,b96,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have b8 : total t p u 8 = false := by
    have eq : total t p u 8 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j11.mp (eq.mp z))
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
  have b36 : total t p u 36 = false := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b39 : total t p u 39 = false := by
    have eq : total t p u 39 = true ↔ (∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 38 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 38 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b48 : total t p u 48 = true := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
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
    exact eq.mpr (j6.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b96 : total t p u 96 = false := by
    have eq : total t p u 96 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b8 b9 b13 b20 b22 b36 b39 b48 b49 b61 b63 b65 b76 b77 b84 b86 b96 b112 b113 b125 b127

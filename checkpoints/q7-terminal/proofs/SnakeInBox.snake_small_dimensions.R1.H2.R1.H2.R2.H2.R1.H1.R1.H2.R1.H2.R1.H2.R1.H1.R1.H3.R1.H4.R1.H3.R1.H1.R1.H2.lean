import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))))) (.fork (.fork (.fork (leaf 4399639) (leaf 37934560485379)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 4276485)))) (.fork (.fork (leaf 4309253) (leaf 4342021)) (.fork (leaf 4374789) (.fork (leaf 8246941245443) (leaf 21441080778755)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 648721082183211673325238550535) (.fork (leaf 4210951) (leaf 4342023))))) (.fork (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (leaf 40134926082057) (leaf 18143619719177)) (.fork (leaf 48933166587913) (.fork (leaf 57729259741193) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293)))) (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 17043571204103) (leaf 43431850270727)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 43432789811215) (leaf 668530540958600925356459376646)) (.fork (leaf 668530539777937239348428750854) (.fork (leaf 44535522664463) (leaf 4260111)))) (.fork (.fork (leaf 79715733987337) (leaf 79716807745551)) (.fork (leaf 79716807745545) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))))) (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)))) (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374801) (leaf 29139004497941)) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 46732801122309))))) (.fork (.fork (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229)) (.fork (leaf 48933971894293) (.fork (leaf 64327134912533) (leaf 4243733)))) (.fork (.fork (leaf 4325653) (leaf 4342037)) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 47830433718279)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854)) (.fork (leaf 688339999733882083300511727622) (.fork (leaf 31339772583959) (leaf 65426780774423)))) (.fork (.fork (leaf 4260119) (leaf 4325655)) (.fork (leaf 48929945346069) (.fork (leaf 48929945346057) (leaf 18143619751945))))) (.fork (.fork (.fork (leaf 48930482233365) (leaf 31337759285257)) (.fork (leaf 693292364427837485998026162184) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)))) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 693292363247137775041065943048) (.fork (leaf 35737953378329) (leaf 53332286906393)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 28] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4374809) (leaf 85214231765019)) (.fork (leaf 85218258296859) (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4374811)))) (.fork (.fork (leaf 18143888236565) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 703197093815532109814848192524) (leaf 18144022454287)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 30] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 708149458509379421723259224078)) (.fork (leaf 18144022437905) (.fork (leaf 35736342749209) (leaf 35736342749201)))) (.fork (.fork (leaf 18143888220177) (leaf 35736342732825)) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 53328528744465))))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 713101823203226734181090525200)) (.fork (leaf 713101823203226734181224742928) (.fork (leaf 713101823203226734181224775696) (leaf 713101823203226734181224775704)))) (.fork (.fork (leaf 4227361) (leaf 4325665)) (.fork (leaf 4342049) (.fork (leaf 4374817) (leaf 54428308889603)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 30239321546759) (leaf 56628540153895))))) (.fork (.fork (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)) (.fork (leaf 4260135) (.fork (leaf 4358439) (leaf 22542605918217)))) (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 4] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 4292907) (leaf 4309291))))) (.fork (.fork (.fork (leaf 4358443) (leaf 95111044505637)) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253)))) (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 35737416605713)))) (.fork (.fork (leaf 32439284441139) (leaf 63225610018867)) (.fork (leaf 757673105447744465411428859922) (.fork (leaf 31339772813363) (leaf 4325683))))) (.fork (.fork (.fork (leaf 99509359501333) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 30239992635415)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 17, 9, 57, 89] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65424633258023) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835439091427274276886) (leaf 4210999)))) (.fork (.fork (leaf 35737953558581) (leaf 31339772813353)) (.fork (leaf 31339772813337) (.fork (leaf 66524279136309) (leaf 35737953558569))))) (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 31339772715033) (.fork (leaf 66524279136297) (leaf 66524279136281)))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 31339638497305) (leaf 66524279119913)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66524279119897) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 66524279021593)))) (.fork (.fork (leaf 70926620696633) (leaf 32439015923739)) (.fork (leaf 67623924949019) (.fork (leaf 35738222026797) (leaf 33539064504365))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 33538661785629) (.fork (leaf 35738356244535) (leaf 69823350956091)))) (.fork (.fork (leaf 69823350956087) (leaf 69823350956063)) (.fork (leaf 69823216705591) (.fork (leaf 70927023349823) (leaf 35738356228129)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70922862567457) (leaf 70922862534689)) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639)))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 46734412161093)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 16, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981)))) (.fork (.fork (leaf 46734412128261) (leaf 55530505150469)) (.fork (leaf 44535388905541) (.fork (leaf 51132995575877) (leaf 47834058006599))))) (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 47833655336967) (.fork (leaf 47834057990151) (leaf 807196751205662006868798095366)))) (.fork (.fork (leaf 44535523123271) (leaf 4260167)) (.fork (leaf 4391239) (.fork (leaf 57729259987013) (leaf 57730333745221)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 57730333810761) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 66527500640329) (.fork (leaf 4227401) (leaf 4260169))))) (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4391241) (leaf 50033081294923)))) (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (.fork (leaf 4211019) (leaf 4342091)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 42336231399437) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188))) (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (.fork (leaf 4227405) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4292941) (leaf 4342093)) (.fork (leaf 4391245) (.fork (leaf 61028197556295) (leaf 43435743043599)))) (.fork (.fork (leaf 52232104534031) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (.fork (leaf 827006209981051255601953849358) (leaf 827006209981051255601953849414)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 6] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391247) (leaf 44535523156041)) (.fork (leaf 44535523155985) (.fork (leaf 44535523123217) (leaf 44535388905489)))) (.fork (.fork (leaf 50033618231379) (leaf 836910939368709853920291733522)) (.fork (leaf 836910939368709852820780105746) (.fork (leaf 4211027) (leaf 4276563))))) (.fork (.fork (.fork (leaf 4391251) (leaf 48933972254741)) (.fork (leaf 64327672045589) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)) (.fork (leaf 66528305946709) (.fork (leaf 4227413) (leaf 4342101)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 58, 10] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 846786653651262990050518417430) (leaf 4211031)))) (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241))))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526963769417)))) (.fork (.fork (leaf 66526426767385) (leaf 51133398278171)) (.fork (leaf 51133398212635) (.fork (leaf 51133398294605) (leaf 51132995575837)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 11] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 861672762837928402911926845468) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4342109) (leaf 4391261)))) (.fork (.fork (leaf 69825364451407) (leaf 69825364418639)) (.fork (leaf 69825364353055) (.fork (leaf 4366867) (leaf 124801751228515))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 57731139264581)))) (.fork (.fork (leaf 881482221023039860632889884708) (leaf 4358501)) (.fork (leaf 57731273482279) (.fork (leaf 56631493189671) (leaf 886434585716887172541300916262)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66527500755017) (leaf 57731273269289)) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561)))) (.fork (.fork (leaf 66527500509225) (leaf 67627146567723)) (.fork (leaf 59930564993069) (.fork (leaf 59930162339885) (leaf 4334095))))) (.fork (.fork (.fork (leaf 65428794531939) (leaf 67627817787491)) (.fork (leaf 64329148555347) (.fork (leaf 64329148555315) (leaf 67627683438643)))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64328208916533) (leaf 921101138278638931019851006004)) (.fork (leaf 921101138278652443468940214356) (.fork (leaf 4243829) (leaf 69827109511283)))) (.fork (.fork (leaf 66528440377399) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279095))))) (.fork (.fork (.fork (leaf 66528440148023) (leaf 69826975162423)) (.fork (leaf 69826975031351) (.fork (leaf 70927023808631) (leaf 931005867666333555936184696888)))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 4227449) (leaf 4276601)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 69827243696219)))) (.fork (.fork (leaf 69827243696187) (leaf 137997233119347)) (.fork (leaf 69827243630683) (.fork (leaf 69827243630651) (leaf 137997233119339))))) (.fork (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 4268551) (.fork (leaf 70927023824959) (leaf 69827243728959)))) (.fork (.fork (leaf 69826975227967) (leaf 69826975096895)) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4235779) (leaf 70927023808609)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023808577) (leaf 70927023611969)) (.fork (leaf 950815326183445870738781503552) (.fork (leaf 4292993) (leaf 4358529)))) (.fork (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4571523) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56, 48, 32, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 110510650499207)) (.fork (leaf 110510650499205) (leaf 970605443289509498214958530568))) (.fork (.fork (leaf 4424073) (leaf 4473225)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 980510172086854270676569718796) (leaf 4440461)))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113811198713999) (leaf 985462536780692576485103419406)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407695) (leaf 4505999)) (.fork (leaf 79724190736521) (.fork (leaf 88520417992841) (leaf 114909770817679)))) (.fork (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))))) (.fork (.fork (.fork (leaf 990414901474535384244131266576) (leaf 123709085196433)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 98416693764227)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 117108525670533)) (.fork (leaf 117110136283269) (.fork (leaf 1000319630567095617528907464724) (leaf 134704470073493)))) (.fork (.fork (leaf 4473237) (leaf 87421711769627)) (.fork (leaf 120407060602907) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4571547)))) (.fork (.fork (leaf 88521223397525) (leaf 121506840682651)) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 105014166282395) (leaf 105014032031887)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 106113677910161) (.fork (leaf 123705863954577) (leaf 123708011454623)))) (.fork (.fork (leaf 106113677893777) (leaf 123705863938193)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454609) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 99517413499013) (.fork (leaf 1044890913106860332580175134758) (leaf 4506023)))) (.fork (.fork (leaf 128105521160329) (leaf 102816082665643)) (.fork (leaf 129204361732267) (.fork (leaf 1054795642494563965795006758954) (leaf 4407723)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506027) (leaf 97318390292525)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805)))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029))))) (.fork (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045)))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)) (.fork (leaf 4506029) (.fork (leaf 105015105904783) (leaf 131403384971407)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131404458745999) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (.fork (leaf 4506031) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766697) (.fork (leaf 132503030833321) (leaf 106114751766673)))) (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 1074605100974805312646807699506) (.fork (leaf 4473267) (leaf 134702591025331)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 122] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101716973494325) (leaf 134702591025205)) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 136905640845493) (leaf 4473269))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 136902151184553)) (.fork (leaf 1089462195056333739222426124344) (.fork (leaf 1089462194798065810292098662456) (leaf 1089445269836591205483652775992)))) (.fork (.fork (leaf 141303955857593) (leaf 4473273)) (.fork (leaf 4522425) (.fork (leaf 4555193) (leaf 105015911276699)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84, 76, 124, 28] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84, 76, 124, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96, 84, 76, 28] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105015911211163) (leaf 138001528610971)) (.fork (leaf 102816351084699) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 106115557187757) (leaf 103916399665325)) (.fork (leaf 139100906021037) (.fork (leaf 106115557138605) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139100905971885)) (.fork (leaf 139100905906333) (.fork (leaf 106115691405487) (leaf 106115691307167)))) (.fork (.fork (leaf 1104319288879598739917588643902) (leaf 1104319288916514748262704726078)) (.fork (leaf 4407743) (.fork (leaf 4522431) (leaf 4555199)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 85, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141300197744829) (leaf 106115691389089)) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 4424129) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271)))) (.fork (.fork (leaf 124807791796355) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1119166711812874212685653246020) (leaf 1119161876109595754168954421316)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473285) (leaf 4538821)) (.fork (leaf 128107668906183) (.fork (leaf 128107668906121) (leaf 132506789224649)))) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))))) (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462)) (.fork (leaf 123710025113807) (.fork (leaf 132507191877839) (leaf 4407759)))) (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 132506252353741) (leaf 132506252353737)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 120410953392339) (leaf 133605092925651)))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242)) (.fork (leaf 4407763) (.fork (leaf 4538835) (leaf 1158785629363652716748094996564))))) (.fork (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 136905641107669) (leaf 4473301)))) (.fork (.fork (leaf 135804653068499) (leaf 122609976631383)) (.fork (leaf 1163737993836125587323841855574) (.fork (leaf 1163730740281207899548793618518) (leaf 123710025179351)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905775325399) (leaf 4407767)) (.fork (leaf 123709622509781) (.fork (leaf 123709622509769) (leaf 136904298930391)))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 136904298930377) (.fork (leaf 141303956119769) (leaf 122610379350171))))) (.fork (.fork (.fork (leaf 121510733439131) (leaf 121510733373595)) (.fork (leaf 138003542139035) (.fork (leaf 122610245066907) (leaf 138003676356763)))) (.fork (.fork (leaf 123709890978005) (leaf 139103322218715)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 105, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139103322218653) (leaf 141304224555229)) (.fork (leaf 123710025195735) (leaf 123710025195727))) (.fork (.fork (leaf 123710025162959) (leaf 123710025162911)) (.fork (leaf 123710025097375) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775))))) (.fork (.fork (.fork (leaf 123710025212121) (leaf 123710025212065)) (.fork (leaf 123709890961617) (.fork (leaf 123709890961569) (leaf 123709890896033)))) (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 4588001) (.fork (leaf 129207986053219) (leaf 133606032564323))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 82] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4473317)) (.fork (leaf 131407277777123) (.fork (leaf 128108608643239) (leaf 135805190037671)))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))))) (.fork (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 1208304440340565946931072008296) (leaf 1208302022488926717672722595944)))) (.fork (.fork (leaf 141303956250857) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 138004616012003)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 132507057873069) (leaf 132507057823917)))) (.fork (.fork (leaf 139104396091565) (leaf 139104127590573)) (.fork (leaf 139104127393965) (.fork (leaf 132507192090831) (leaf 132507192090799))))) (.fork (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 132507191861423) (.fork (leaf 1223161534422098876556561989742) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (leaf 132507192107217)) (.fork (leaf 132507192074449) (.fork (leaf 132507057856721) (leaf 1228113899115946189564484649072)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))) (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))))) (.fork (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (.fork (leaf 135806129692899) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (leaf 135805995344083)) (.fork (leaf 138005018599603) (.fork (leaf 139104933028083) (leaf 136905641320661)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664330421))))) (.fork (.fork (.fork (leaf 136905775538391) (leaf 136905775440087)) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 4555255) (leaf 136905775456441)))) (.fork (.fork (leaf 136905641238745) (leaf 136905641238713)) (.fork (leaf 136905641107641) (.fork (leaf 136904835801273) (leaf 1247920940039696207939779362936)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 92] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 108, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [116, 108, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 1247920940039705221737177874552) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 139105067229307))))) (.fork (.fork (.fork (leaf 139105067163835) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 139105067245789)))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4489725)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522493) (leaf 4555261)) (.fork (leaf 4432411) (.fork (leaf 141304224751857) (leaf 141304224751841)))) (.fork (.fork (leaf 141304224751809) (leaf 141304224686305)) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250849))))) (.fork (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 1302559)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103)))) (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1531963))))) (.fork (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279)))) (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1679437) (.fork (leaf 1695823) (leaf 1712209)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 23 (by decide)),⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 37 (by decide)),⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1843297)))) (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999))))) (.fork (.fork (.fork (leaf 1990771) (leaf 2007157)) (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2105473)))) (.fork (.fork (leaf 137998441078801) (leaf 138000722780211)) (.fork (leaf 138003004481621) (.fork (leaf 9663807499) (leaf 9664815120)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 56 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 24 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 13825064971))))) (.fork (.fork (.fork (leaf 13825564750) (leaf 14227767307)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 16643981323)))) (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 11 0 (by decide)),(jointC h 4 1 11 0 (by decide))⟩,⟨(jointC h 4 0 22 0 (by decide)),⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩,⟨(jointC h 4 0 31 0 (by decide)),⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 0 41 0 (by decide))⟩,⟨(jointC h 4 0 55 0 (by decide)),⟨(jointC h 4 1 55 0 (by decide)),(jointC h 4 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 61 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩,⟨(jointC h 7 0 8 1 (by decide)),⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 16 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 105562780467216) (leaf 9664225296)))) (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 131951059927056) (leaf 136349106503696))))) (.fork (.fork (.fork (leaf 138548129792016) (leaf 10201751576)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526)))) (.fork (.fork (leaf 12886106176) (leaf 13825630286)) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16107331696)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩,⟨(jointC h 7 0 26 0 (by decide)),⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩,⟨(jointC h 7 0 42 0 (by decide)),⟨(jointC h 7 0 55 0 (by decide)),(jointC h 7 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 1 11 0 (by decide))⟩,⟨(jointC h 8 1 22 0 (by decide)),⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 31 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩,⟨(jointC h 8 1 41 0 (by decide)),⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16644202616) (leaf 16912638076)) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 105563317338136) (leaf 10201096216))))) (.fork (.fork (.fork (leaf 13087473688) (leaf 113259898847256)) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 131951596797976)))) (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 59 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩,⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩⟩,⟨⟨(jointC h 11 0 22 0 (by decide)),(jointC h 11 0 25 0 (by decide))⟩,⟨(jointC h 11 0 26 0 (by decide)),⟨(jointC h 11 0 31 0 (by decide)),(jointC h 11 0 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 11 0 32 1 (by decide)),(jointC h 11 0 38 0 (by decide))⟩,⟨(jointC h 11 0 41 0 (by decide)),⟨(jointC h 11 0 42 0 (by decide)),(jointC h 11 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 11 0 59 0 (by decide)),(jointC h 11 0 61 0 (by decide))⟩,⟨(jointC h 16 1 22 0 (by decide)),⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12214255651) (leaf 12885426211)) (.fork (leaf 12886237248) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 16643981347))))) (.fork (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 105564793733166)))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩,⟨(jointC h 16 1 31 0 (by decide)),⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 41 0 (by decide)),(jointC h 16 1 41 0 (by decide))⟩,⟨(jointC h 16 0 55 0 (by decide)),⟨(jointC h 16 1 55 0 (by decide)),(jointC h 16 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩,⟨(jointC h 22 0 25 0 (by decide)),⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 32 1 (by decide))⟩,⟨(jointC h 22 0 38 0 (by decide)),⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 138550143057966) (.fork (leaf 100067638165556) (leaf 105565196386356)))) (.fork (.fork (leaf 13087703092) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 131953475846196))))) (.fork (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 105565330604086) (.fork (leaf 12214362166) (leaf 113261912113206)))) (.fork (.fork (leaf 116560447045686) (leaf 117659958689846)) (.fork (leaf 131953610063926) (.fork (leaf 136351656640566) (leaf 138550679928886)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 55 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩,⟨(jointC h 22 0 61 0 (by decide)),⟨(jointC h 25 0 26 0 (by decide)),(jointC h 25 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 32 1 (by decide)),(jointC h 25 0 38 0 (by decide))⟩,⟨(jointC h 25 0 41 0 (by decide)),⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩,⟨(jointC h 26 0 31 0 (by decide)),⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩,⟨(jointC h 26 0 55 0 (by decide)),⟨(jointC h 26 0 59 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496)))) (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (.fork (leaf 13825065027) (leaf 13826023502))))) (.fork (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 16643981379)))) (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 131955220676686)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩,⟨(jointC h 31 0 38 0 (by decide)),⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 55 0 (by decide)),(jointC h 31 0 59 0 (by decide))⟩,⟨(jointC h 31 0 61 0 (by decide)),⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 1 41 0 (by decide))⟩,⟨(jointC h 32 0 55 0 (by decide)),⟨(jointC h 32 1 55 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩,⟨(jointC h 38 0 41 0 (by decide)),⟨(jointC h 38 0 42 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136353267253326) (leaf 138552290541646)) (.fork (leaf 131955623329876) (.fork (leaf 136353669906516) (leaf 138552693194836)))) (.fork (.fork (leaf 131955757547606) (leaf 136353804124246)) (.fork (leaf 138552827412566) (.fork (leaf 136355548954736) (leaf 138554572243056))))) (.fork (.fork (.fork (leaf 138555109113976) (leaf 2236427)) (.fork (leaf 2236555) (.fork (leaf 2301963) (leaf 2433035)))) (.fork (.fork (leaf 2433163) (leaf 2629643)) (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2727947)))))) :=
  ⟨⟨⟨⟨(jointC h 38 0 59 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩,⟨(jointC h 41 0 55 0 (by decide)),⟨(jointC h 41 0 59 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 42 0 55 0 (by decide)),(jointC h 42 0 59 0 (by decide))⟩,⟨(jointC h 42 0 61 0 (by decide)),⟨(jointC h 55 0 59 0 (by decide)),(jointC h 55 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩,⟨(endpointC h 4 1 7 0 (by decide)),⟨(endpointC h 4 0 11 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 31 0 (by decide))⟩,⟨(endpointC h 4 0 35 0 (by decide)),⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3088395) (leaf 3285003)) (.fork (leaf 3285131) (.fork (leaf 3514507) (leaf 3678219)))) (.fork (.fork (leaf 3678347) (leaf 4071435)) (.fork (leaf 4071563) (.fork (leaf 17516593168) (leaf 18858770448))))) (.fork (.fork (.fork (leaf 19932512272) (leaf 20872036368)) (.fork (leaf 21543125008) (.fork (leaf 22079995920) (leaf 22348431376)))) (.fork (.fork (leaf 22482649104) (leaf 25301221392)) (.fork (leaf 32280543248) (.fork (leaf 33354285072) (leaf 33891155984)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),⟨(endpointC h 4 1 21 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),⟨(endpointC h 7 0 1 0 (by decide)),(endpointC h 7 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 26 0 (by decide))⟩,⟨(endpointC h 7 0 31 0 (by decide)),⟨(endpointC h 7 0 35 0 (by decide)),(endpointC h 7 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 38 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩,⟨(endpointC h 7 0 47 1 (by decide)),⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34159591440) (leaf 2236563)) (.fork (leaf 2302099) (.fork (leaf 2433171) (leaf 2531475)))) (.fork (.fork (leaf 2629779) (leaf 2695315)) (.fork (leaf 2728083) (.fork (leaf 3088531) (leaf 3285139))))) (.fork (.fork (.fork (leaf 3580051) (leaf 3678355)) (.fork (leaf 3842195) (.fork (leaf 4071571) (leaf 4169875)))) (.fork (.fork (leaf 18321965080) (leaf 19127271448)) (.fork (leaf 19932577816) (.fork (leaf 20201013272) (leaf 20737884184)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 61 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩,⟨(endpointC h 8 1 11 0 (by decide)),⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 35 0 (by decide))⟩,⟨(endpointC h 8 1 37 0 (by decide)),⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩,⟨(endpointC h 8 1 41 1 (by decide)),⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 7 0 (by decide)),(endpointC h 11 0 13 0 (by decide))⟩,⟨(endpointC h 11 0 19 0 (by decide)),⟨(endpointC h 11 0 21 0 (by decide)),(endpointC h 11 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20872101912) (leaf 21543190552)) (.fork (leaf 22080061464) (.fork (leaf 22348496920) (leaf 22482714648)))) (.fork (.fork (leaf 23959109656) (leaf 24093327384)) (.fork (leaf 25301286936) (.fork (leaf 25703940120) (leaf 26911899672))))) (.fork (.fork (.fork (leaf 28925165592) (leaf 30133125144)) (.fork (leaf 31475302424) (.fork (leaf 32280608792) (leaf 33354350616)))) (.fork (.fork (leaf 33891221528) (leaf 34159656984)) (.fork (leaf 2236451) (.fork (leaf 2236579) (leaf 2301987)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 26 0 (by decide)),(endpointC h 11 0 31 0 (by decide))⟩,⟨(endpointC h 11 0 35 0 (by decide)),⟨(endpointC h 11 0 37 0 (by decide)),(endpointC h 11 0 38 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 49 0 (by decide)),(endpointC h 11 0 50 0 (by decide))⟩,⟨(endpointC h 11 0 59 0 (by decide)),⟨(endpointC h 11 0 62 0 (by decide)),(endpointC h 11 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 22 1 (by decide)),(endpointC h 11 0 31 1 (by decide))⟩,⟨(endpointC h 11 0 41 1 (by decide)),⟨(endpointC h 11 0 47 1 (by decide)),(endpointC h 11 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 59 1 (by decide)),(endpointC h 11 0 61 1 (by decide))⟩,⟨(endpointC h 16 0 7 0 (by decide)),⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2629667) (leaf 2695203))) (.fork (.fork (leaf 2727971) (leaf 3088419)) (.fork (leaf 3285027) (.fork (leaf 3285155) (leaf 3678243))))) (.fork (.fork (.fork (leaf 3678371) (leaf 4071459)) (.fork (leaf 4071587) (.fork (leaf 18322145326) (leaf 18859016238)))) (.fork (.fork (leaf 19932758062) (leaf 20738064430)) (.fork (leaf 21543370798) (.fork (leaf 22080241710) (leaf 25301467182)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩,⟨(endpointC h 16 0 7 1 (by decide)),⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 31 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩,⟨(endpointC h 16 1 55 1 (by decide)),⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 11 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 25 0 (by decide))⟩,⟨(endpointC h 22 0 31 0 (by decide)),⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912079918) (leaf 29327999022)) (.fork (leaf 30133305390) (.fork (leaf 32280789038) (leaf 33354530862)))) (.fork (.fork (leaf 34159837230) (leaf 18322194484)) (.fork (leaf 19932807220) (.fork (leaf 21543419956) (leaf 22080290868))))) (.fork (.fork (.fork (leaf 25301516340) (leaf 26912129076)) (.fork (leaf 28925394996) (.fork (leaf 30133354548) (leaf 32280838196)))) (.fork (.fork (leaf 33354580020) (leaf 34159886388)) (.fork (leaf 18322210870) (.fork (leaf 18859081782) (leaf 19932823606)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 25 1 (by decide))⟩,⟨(endpointC h 22 0 31 1 (by decide)),⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 61 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩,⟨(endpointC h 25 0 19 0 (by decide)),⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩,⟨(endpointC h 25 0 22 1 (by decide)),⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 25 0 61 1 (by decide))⟩,⟨(endpointC h 26 0 7 0 (by decide)),⟨(endpointC h 26 0 11 0 (by decide)),(endpointC h 26 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 22348742710) (.fork (leaf 22885613622) (leaf 26912145462)))) (.fork (.fork (leaf 28925411382) (leaf 30133370934)) (.fork (leaf 32280854582) (.fork (leaf 33354596406) (leaf 34159902774))))) (.fork (.fork (.fork (leaf 17516986432) (leaf 18322292800)) (.fork (leaf 18859163712) (.fork (leaf 19932905536) (leaf 21543518272)))) (.fork (.fork (leaf 22080389184) (leaf 23019913280)) (.fork (leaf 25301614656) (.fork (leaf 26912227392) (leaf 30133452864)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩,⟨(endpointC h 26 0 37 0 (by decide)),⟨(endpointC h 26 0 41 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 22 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩,⟨(endpointC h 26 0 47 1 (by decide)),⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 26 0 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 1 0 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩,⟨(endpointC h 31 0 11 0 (by decide)),⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 35 0 (by decide)),(endpointC h 31 0 42 0 (by decide))⟩,⟨(endpointC h 31 0 59 0 (by decide)),⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32280936512) (leaf 33354678336)) (.fork (leaf 34159984704) (.fork (leaf 2236483) (leaf 2236611)))) (.fork (.fork (leaf 2302019) (leaf 2433091)) (.fork (leaf 2433219) (.fork (leaf 2629699) (leaf 2695235))))) (.fork (.fork (.fork (leaf 2728003) (leaf 2744387)) (.fork (leaf 3088451) (.fork (leaf 3285059) (leaf 3285187)))) (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3940419) (.fork (leaf 4071491) (leaf 4071619)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 47 1 (by decide)),(endpointC h 31 0 55 1 (by decide))⟩,⟨(endpointC h 31 0 61 1 (by decide)),⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩,⟨(endpointC h 32 1 19 0 (by decide)),⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩,⟨(endpointC h 32 0 59 0 (by decide)),⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 31 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 0 47 1 (by decide)),⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322407502) (leaf 18859278414)) (.fork (leaf 19933020238) (.fork (leaf 20738326606) (leaf 21543632974)))) (.fork (.fork (leaf 22080503886) (leaf 25301729358)) (.fork (leaf 26912342094) (.fork (leaf 29328261198) (leaf 30133567566))))) (.fork (.fork (.fork (leaf 31073091662) (leaf 32281051214)) (.fork (leaf 33354793038) (.fork (leaf 34160099406) (leaf 18322456660)))) (.fork (.fork (leaf 19933069396) (leaf 21543682132)) (.fork (leaf 22080553044) (.fork (leaf 26912391252) (leaf 30133616724)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 11 0 (by decide))⟩,⟨(endpointC h 38 0 19 0 (by decide)),⟨(endpointC h 38 0 25 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 35 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩,⟨(endpointC h 38 0 7 1 (by decide)),⟨(endpointC h 38 0 25 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 38 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩,⟨(endpointC h 38 0 55 1 (by decide)),⟨(endpointC h 38 0 61 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩,⟨(endpointC h 41 0 35 0 (by decide)),⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33354842196) (leaf 34160148564)) (.fork (leaf 18322473046) (.fork (leaf 19933085782) (leaf 22080569430)))) (.fork (.fork (leaf 26912407638) (leaf 28925673558)) (.fork (leaf 30133633110) (.fork (leaf 33354858582) (leaf 34160164950))))) (.fork (.fork (.fork (leaf 17517379696) (leaf 18322686064)) (.fork (leaf 18859556976) (.fork (leaf 19933298800) (leaf 20201734256)))) (.fork (.fork (leaf 20738605168) (leaf 21543911536)) (.fork (leaf 22080782448) (.fork (leaf 22349217904) (leaf 23020306544)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 41 0 61 1 (by decide))⟩,⟨(endpointC h 42 0 7 0 (by decide)),⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 22 1 (by decide))⟩,⟨(endpointC h 42 0 31 1 (by decide)),⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 42 0 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 1 0 (by decide)),(endpointC h 55 0 7 0 (by decide))⟩,⟨(endpointC h 55 0 11 0 (by decide)),⟨(endpointC h 55 0 19 0 (by decide)),(endpointC h 55 0 21 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩,⟨(endpointC h 55 0 35 0 (by decide)),⟨(endpointC h 55 0 37 0 (by decide)),(endpointC h 55 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25302007920) (leaf 25704661104)) (.fork (leaf 26912620656) (.fork (leaf 27717927024) (leaf 28925886576)))) (.fork (.fork (leaf 30133846128) (leaf 31476023408)) (.fork (leaf 32281329776) (.fork (leaf 33355071600) (leaf 33891942512))))) (.fork (.fork (.fork (leaf 34160377968) (leaf 18322751608)) (.fork (leaf 19933364344) (.fork (leaf 21543977080) (leaf 22080847992)))) (.fork (.fork (leaf 26912686200) (leaf 30133911672)) (.fork (leaf 32281395320) (.fork (leaf 33355137144) (leaf 34160443512)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 59 0 (by decide)),(endpointC h 55 0 62 0 (by decide))⟩,⟨(endpointC h 55 0 7 1 (by decide)),⟨(endpointC h 55 0 13 1 (by decide)),(endpointC h 55 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 41 1 (by decide))⟩,⟨(endpointC h 55 0 47 1 (by decide)),⟨(endpointC h 55 0 55 1 (by decide)),(endpointC h 55 0 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 61 1 (by decide)),(endpointC h 59 0 7 0 (by decide))⟩,⟨(endpointC h 59 0 19 0 (by decide)),⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 31 1 (by decide))⟩,⟨(endpointC h 59 0 47 1 (by decide)),⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 59 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 17517478012) (leaf 18322784380)) (.fork (leaf 18859655292) (.fork (leaf 19262308476) (leaf 19933397116)))) (.fork (.fork (leaf 20872921212) (leaf 21544009852)) (.fork (leaf 22080880764) (.fork (leaf 22349316220) (leaf 22483533948))))) (.fork (.fork (.fork (leaf 23020404860) (leaf 25302106236)) (.fork (leaf 26912718972) (.fork (leaf 28925984892) (leaf 29328638076)))) (.fork (.fork (leaf 30133944444) (leaf 31610339452)) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 1 0 (by decide)),(endpointC h 61 0 7 0 (by decide))⟩,⟨(endpointC h 61 0 11 0 (by decide)),⟨(endpointC h 61 0 14 0 (by decide)),(endpointC h 61 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 26 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩,⟨(endpointC h 61 0 35 0 (by decide)),⟨(endpointC h 61 0 37 0 (by decide)),(endpointC h 61 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 42 0 (by decide)),(endpointC h 61 0 59 0 (by decide))⟩,⟨(endpointC h 61 0 7 1 (by decide)),⟨(endpointC h 61 0 22 1 (by decide)),(endpointC h 61 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 42 1 (by decide))⟩,⟨(endpointC h 61 0 47 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4276483) (leaf 4309251)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))))) (.fork (.fork (.fork (leaf 4399639) (leaf 37934560485379)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 4276485)))) (.fork (.fork (leaf 4309253) (leaf 4342021)) (.fork (leaf 4374789) (.fork (leaf 8246941245443) (leaf 21441080778755)))))) (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 648721082183211673325238550535) (.fork (leaf 4210951) (leaf 4342023))))) (.fork (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))) (.fork (.fork (leaf 40134926082057) (leaf 18143619719177)) (.fork (leaf 48933166587913) (.fork (leaf 57729259741193) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293)))) (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 17043571204103) (leaf 43431850270727)))))) (.fork (.fork (.fork (.fork (leaf 43432789811215) (leaf 668530540958600925356459376646)) (.fork (leaf 668530539777937239348428750854) (.fork (leaf 44535522664463) (leaf 4260111)))) (.fork (.fork (leaf 79715733987337) (leaf 79716807745551)) (.fork (leaf 79716807745545) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360))))) (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)))) (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4374801) (leaf 29139004497941)) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 46732801122309))))) (.fork (.fork (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229)) (.fork (leaf 48933971894293) (.fork (leaf 64327134912533) (leaf 4243733)))) (.fork (.fork (leaf 4325653) (leaf 4342037)) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 47830433718279)))))) (.fork (.fork (.fork (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854)) (.fork (leaf 688339999733882083300511727622) (.fork (leaf 31339772583959) (leaf 65426780774423)))) (.fork (.fork (leaf 4260119) (leaf 4325655)) (.fork (leaf 48929945346069) (.fork (leaf 48929945346057) (leaf 18143619751945))))) (.fork (.fork (.fork (leaf 48930482233365) (leaf 31337759285257)) (.fork (leaf 693292364427837485998026162184) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)))) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 693292363247137775041065943048) (.fork (leaf 35737953378329) (leaf 53332286906393))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4374809) (leaf 85214231765019)) (.fork (leaf 85218258296859) (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4374811)))) (.fork (.fork (leaf 18143888236565) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 703197093815532109814848192524) (leaf 18144022454287)))))) (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 708149458509379421723259224078)) (.fork (leaf 18144022437905) (.fork (leaf 35736342749209) (leaf 35736342749201)))) (.fork (.fork (leaf 18143888220177) (leaf 35736342732825)) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 53328528744465))))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 713101823203226734181090525200)) (.fork (leaf 713101823203226734181224742928) (.fork (leaf 713101823203226734181224775696) (leaf 713101823203226734181224775704)))) (.fork (.fork (leaf 4227361) (leaf 4325665)) (.fork (leaf 4342049) (.fork (leaf 4374817) (leaf 54428308889603))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 55528894341157) (.fork (leaf 30239321546759) (leaf 56628540153895))))) (.fork (.fork (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047)) (.fork (leaf 4260135) (.fork (leaf 4358439) (leaf 22542605918217)))) (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)))))) (.fork (.fork (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 4292907) (leaf 4309291))))) (.fork (.fork (.fork (leaf 4358443) (leaf 95111044505637)) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253)))) (.fork (.fork (leaf 95111849812005) (leaf 95110776004621)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 35737416605713)))) (.fork (.fork (leaf 32439284441139) (leaf 63225610018867)) (.fork (leaf 757673105447744465411428859922) (.fork (leaf 31339772813363) (leaf 4325683))))) (.fork (.fork (.fork (leaf 99509359501333) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 30239992635415)))))) (.fork (.fork (.fork (.fork (leaf 65424633258023) (leaf 767577834835439090877182820374)) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 767577834835439091427274276886) (leaf 4210999)))) (.fork (.fork (leaf 35737953558581) (leaf 31339772813353)) (.fork (leaf 31339772813337) (.fork (leaf 66524279136309) (leaf 35737953558569))))) (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 31339772715033) (.fork (leaf 66524279136297) (leaf 66524279136281)))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 31339638497305) (leaf 66524279119913)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524279119897) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 66524279021593)))) (.fork (.fork (leaf 70926620696633) (leaf 32439015923739)) (.fork (leaf 67623924949019) (.fork (leaf 35738222026797) (leaf 33539064504365))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 33538661785629) (.fork (leaf 35738356244535) (leaf 69823350956091)))) (.fork (.fork (leaf 69823350956087) (leaf 69823350956063)) (.fork (leaf 69823216705591) (.fork (leaf 70927023349823) (leaf 35738356228129)))))) (.fork (.fork (.fork (.fork (leaf 70922862567457) (leaf 70922862534689)) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4358465) (.fork (leaf 4374849) (leaf 4399639)))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 46734412161093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981)))) (.fork (.fork (leaf 46734412128261) (leaf 55530505150469)) (.fork (leaf 44535388905541) (.fork (leaf 51132995575877) (leaf 47834058006599))))) (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 47833655336967) (.fork (leaf 47834057990151) (leaf 807196751205662006868798095366)))) (.fork (.fork (leaf 44535523123271) (leaf 4260167)) (.fork (leaf 4391239) (.fork (leaf 57729259987013) (leaf 57730333745221)))))) (.fork (.fork (.fork (.fork (leaf 57730333810761) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 66527500640329) (.fork (leaf 4227401) (leaf 4260169))))) (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4391241) (leaf 50033081294923)))) (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 44535523156043) (.fork (leaf 4211019) (leaf 4342091)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42336231399437) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188))) (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (.fork (leaf 4227405) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4292941) (leaf 4342093)) (.fork (leaf 4391245) (.fork (leaf 61028197556295) (leaf 43435743043599)))) (.fork (.fork (leaf 52232104534031) (leaf 827006209981051255051862458382)) (.fork (leaf 827006209981051255601953816590) (.fork (leaf 827006209981051255601953849358) (leaf 827006209981051255601953849414)))))) (.fork (.fork (.fork (.fork (leaf 4391247) (leaf 44535523156041)) (.fork (leaf 44535523155985) (.fork (leaf 44535523123217) (leaf 44535388905489)))) (.fork (.fork (leaf 50033618231379) (leaf 836910939368709853920291733522)) (.fork (leaf 836910939368709852820780105746) (.fork (leaf 4211027) (leaf 4276563))))) (.fork (.fork (.fork (leaf 4391251) (leaf 48933972254741)) (.fork (leaf 64327672045589) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 841863304062557166928214507588)) (.fork (leaf 66528305946709) (.fork (leaf 4227413) (leaf 4342101))))))) (.fork (.fork (.fork (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 846786653651262990050518417430) (leaf 4211031)))) (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241))))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526963769417)))) (.fork (.fork (leaf 66526426767385) (leaf 51133398278171)) (.fork (leaf 51133398212635) (.fork (leaf 51133398294605) (leaf 51132995575837)))))) (.fork (.fork (.fork (.fork (leaf 861672762837928402911926845468) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4342109) (leaf 4391261)))) (.fork (.fork (leaf 69825364451407) (leaf 69825364418639)) (.fork (leaf 69825364353055) (.fork (leaf 4366867) (leaf 124801751228515))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4276579)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 57731139264581)))) (.fork (.fork (leaf 881482221023039860632889884708) (leaf 4358501)) (.fork (leaf 57731273482279) (.fork (leaf 56631493189671) (leaf 886434585716887172541300916262)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66527500755017) (leaf 57731273269289)) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561)))) (.fork (.fork (leaf 66527500509225) (leaf 67627146567723)) (.fork (leaf 59930564993069) (.fork (leaf 59930162339885) (leaf 4334095))))) (.fork (.fork (.fork (leaf 65428794531939) (leaf 67627817787491)) (.fork (leaf 64329148555347) (.fork (leaf 64329148555315) (leaf 67627683438643)))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))))) (.fork (.fork (.fork (.fork (leaf 64328208916533) (leaf 921101138278638931019851006004)) (.fork (leaf 921101138278652443468940214356) (.fork (leaf 4243829) (leaf 69827109511283)))) (.fork (.fork (leaf 66528440377399) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279095))))) (.fork (.fork (.fork (leaf 66528440148023) (leaf 69826975162423)) (.fork (leaf 69826975031351) (.fork (leaf 70927023808631) (leaf 931005867666333555936184696888)))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 4227449) (leaf 4276601))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 69827243696219)))) (.fork (.fork (leaf 69827243696187) (leaf 137997233119347)) (.fork (leaf 69827243630683) (.fork (leaf 69827243630651) (leaf 137997233119339))))) (.fork (.fork (.fork (leaf 137997233119323) (leaf 137997233119291)) (.fork (leaf 4268551) (.fork (leaf 70927023824959) (leaf 69827243728959)))) (.fork (.fork (leaf 69826975227967) (leaf 69826975096895)) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4235779) (leaf 70927023808609)))))) (.fork (.fork (.fork (.fork (leaf 70927023808577) (leaf 70927023611969)) (.fork (leaf 950815326183445870738781503552) (.fork (leaf 4292993) (leaf 4358529)))) (.fork (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4571523) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 110510650499207)) (.fork (leaf 110510650499205) (leaf 970605443289509498214958530568))) (.fork (.fork (leaf 4424073) (leaf 4473225)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 980510172086854270676569718796) (leaf 4440461)))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113811198713999) (leaf 985462536780692576485103419406)))))) (.fork (.fork (.fork (.fork (leaf 4407695) (leaf 4505999)) (.fork (leaf 79724190736521) (.fork (leaf 88520417992841) (leaf 114909770817679)))) (.fork (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))))) (.fork (.fork (.fork (leaf 990414901474535384244131266576) (leaf 123709085196433)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 98416693764227))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 117108525670533)) (.fork (leaf 117110136283269) (.fork (leaf 1000319630567095617528907464724) (leaf 134704470073493)))) (.fork (.fork (leaf 4473237) (leaf 87421711769627)) (.fork (leaf 120407060602907) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4571547)))) (.fork (.fork (leaf 88521223397525) (leaf 121506840682651)) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 105014166282395) (leaf 105014032031887)))))) (.fork (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 106113677910161) (.fork (leaf 123705863954577) (leaf 123708011454623)))) (.fork (.fork (leaf 106113677893777) (leaf 123705863938193)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454609) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 99517413499013) (.fork (leaf 1044890913106860332580175134758) (leaf 4506023)))) (.fork (.fork (leaf 128105521160329) (leaf 102816082665643)) (.fork (leaf 129204361732267) (.fork (leaf 1054795642494563965795006758954) (leaf 4407723)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506027) (leaf 97318390292525)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805)))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029))))) (.fork (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045)))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)) (.fork (leaf 4506029) (.fork (leaf 105015105904783) (leaf 131403384971407)))))) (.fork (.fork (.fork (.fork (leaf 131404458745999) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (.fork (leaf 4506031) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766697) (.fork (leaf 132503030833321) (leaf 106114751766673)))) (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 1074605100974805312646807699506) (.fork (leaf 4473267) (leaf 134702591025331))))))) (.fork (.fork (.fork (.fork (.fork (leaf 101716973494325) (leaf 134702591025205)) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)))) (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 136905640845493) (leaf 4473269))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 136902151184553)) (.fork (leaf 1089462195056333739222426124344) (.fork (leaf 1089462194798065810292098662456) (leaf 1089445269836591205483652775992)))) (.fork (.fork (leaf 141303955857593) (leaf 4473273)) (.fork (leaf 4522425) (.fork (leaf 4555193) (leaf 105015911276699)))))) (.fork (.fork (.fork (.fork (leaf 105015911211163) (leaf 138001528610971)) (.fork (leaf 102816351084699) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 106115557187757) (leaf 103916399665325)) (.fork (leaf 139100906021037) (.fork (leaf 106115557138605) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139100905971885)) (.fork (leaf 139100905906333) (.fork (leaf 106115691405487) (leaf 106115691307167)))) (.fork (.fork (leaf 1104319288879598739917588643902) (leaf 1104319288916514748262704726078)) (.fork (leaf 4407743) (.fork (leaf 4522431) (leaf 4555199))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141300197744829) (leaf 106115691389089)) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 4424129) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4571585) (leaf 4596271)))) (.fork (.fork (leaf 124807791796355) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1119166711812874212685653246020) (leaf 1119161876109595754168954421316)))))) (.fork (.fork (.fork (.fork (leaf 4473285) (leaf 4538821)) (.fork (leaf 128107668906183) (.fork (leaf 128107668906121) (leaf 132506789224649)))) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))))) (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462)) (.fork (leaf 123710025113807) (.fork (leaf 132507191877839) (leaf 4407759)))) (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 132506252353741) (leaf 132506252353737))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 120410953392339) (leaf 133605092925651)))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242)) (.fork (leaf 4407763) (.fork (leaf 4538835) (leaf 1158785629363652716748094996564))))) (.fork (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 136905641107669) (leaf 4473301)))) (.fork (.fork (leaf 135804653068499) (leaf 122609976631383)) (.fork (leaf 1163737993836125587323841855574) (.fork (leaf 1163730740281207899548793618518) (leaf 123710025179351)))))) (.fork (.fork (.fork (.fork (leaf 136905775325399) (leaf 4407767)) (.fork (leaf 123709622509781) (.fork (leaf 123709622509769) (leaf 136904298930391)))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 136904298930377) (.fork (leaf 141303956119769) (leaf 122610379350171))))) (.fork (.fork (.fork (leaf 121510733439131) (leaf 121510733373595)) (.fork (leaf 138003542139035) (.fork (leaf 122610245066907) (leaf 138003676356763)))) (.fork (.fork (leaf 123709890978005) (leaf 139103322218715)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139103322218653) (leaf 141304224555229)) (.fork (leaf 123710025195735) (leaf 123710025195727))) (.fork (.fork (leaf 123710025162959) (leaf 123710025162911)) (.fork (leaf 123710025097375) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775))))) (.fork (.fork (.fork (leaf 123710025212121) (leaf 123710025212065)) (.fork (leaf 123709890961617) (.fork (leaf 123709890961569) (leaf 123709890896033)))) (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)))))) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 4588001) (.fork (leaf 129207986053219) (leaf 133606032564323))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4473317)) (.fork (leaf 131407277777123) (.fork (leaf 128108608643239) (leaf 135805190037671)))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))))) (.fork (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 1208304440340565946931072008296) (leaf 1208302022488926717672722595944)))) (.fork (.fork (leaf 141303956250857) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 138004616012003)))))) (.fork (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 132507057873069) (leaf 132507057823917)))) (.fork (.fork (leaf 139104396091565) (leaf 139104127590573)) (.fork (leaf 139104127393965) (.fork (leaf 132507192090831) (leaf 132507192090799))))) (.fork (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 132507191861423) (.fork (leaf 1223161534422098876556561989742) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (leaf 132507192107217)) (.fork (leaf 132507192074449) (.fork (leaf 132507057856721) (leaf 1228113899115946189564484649072))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))) (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))))) (.fork (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (.fork (leaf 135806129692899) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (leaf 135805995344083)) (.fork (leaf 138005018599603) (.fork (leaf 139104933028083) (leaf 136905641320661)))))) (.fork (.fork (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664330421))))) (.fork (.fork (.fork (leaf 136905775538391) (leaf 136905775440087)) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 4555255) (leaf 136905775456441)))) (.fork (.fork (leaf 136905641238745) (leaf 136905641238713)) (.fork (leaf 136905641107641) (.fork (leaf 136904835801273) (leaf 1247920940039696207939779362936))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 1247920940039705221737177874552) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 139105067229307))))) (.fork (.fork (.fork (leaf 139105067163835) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 139105067245789)))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4489725)))))) (.fork (.fork (.fork (.fork (leaf 4522493) (leaf 4555261)) (.fork (leaf 4432411) (.fork (leaf 141304224751857) (leaf 141304224751841)))) (.fork (.fork (leaf 141304224751809) (leaf 141304224686305)) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250849))))) (.fork (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 1089541) (leaf 1105927)))) (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 1302559)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103)))) (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1450033) (.fork (leaf 1515577) (leaf 1531963))))) (.fork (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279)))) (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1679437) (.fork (leaf 1695823) (leaf 1712209)))))) (.fork (.fork (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1843297)))) (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999))))) (.fork (.fork (.fork (leaf 1990771) (leaf 2007157)) (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2105473)))) (.fork (.fork (leaf 137998441078801) (leaf 138000722780211)) (.fork (leaf 138003004481621) (.fork (leaf 9663807499) (leaf 9664815120))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 13825064971))))) (.fork (.fork (.fork (leaf 13825564750) (leaf 14227767307)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 16643981323)))) (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))))) (.fork (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 105562780467216) (leaf 9664225296)))) (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 117657408552976) (.fork (leaf 131951059927056) (leaf 136349106503696))))) (.fork (.fork (.fork (leaf 138548129792016) (leaf 10201751576)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526)))) (.fork (.fork (leaf 12886106176) (leaf 13825630286)) (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16107331696)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16644202616) (leaf 16912638076)) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 105563317338136) (leaf 10201096216))))) (.fork (.fork (.fork (leaf 13087473688) (leaf 113259898847256)) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 131951596797976)))) (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))))) (.fork (.fork (.fork (.fork (leaf 12214255651) (leaf 12885426211)) (.fork (leaf 12886237248) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 14227767331) (leaf 14228414548)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 16643981347))))) (.fork (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 105564793733166)))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 138550143057966) (.fork (leaf 100067638165556) (leaf 105565196386356)))) (.fork (.fork (leaf 13087703092) (leaf 113261777895476)) (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 131953475846196))))) (.fork (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 105565330604086) (.fork (leaf 12214362166) (leaf 113261912113206)))) (.fork (.fork (leaf 116560447045686) (leaf 117659958689846)) (.fork (leaf 131953610063926) (.fork (leaf 136351656640566) (leaf 138550679928886)))))) (.fork (.fork (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 113262583201856) (.fork (leaf 116561118134336) (leaf 117660629778496)))) (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (.fork (leaf 13825065027) (leaf 13826023502))))) (.fork (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 16643981379)))) (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 131955220676686)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136353267253326) (leaf 138552290541646)) (.fork (leaf 131955623329876) (.fork (leaf 136353669906516) (leaf 138552693194836)))) (.fork (.fork (leaf 131955757547606) (leaf 136353804124246)) (.fork (leaf 138552827412566) (.fork (leaf 136355548954736) (leaf 138554572243056))))) (.fork (.fork (.fork (leaf 138555109113976) (leaf 2236427)) (.fork (leaf 2236555) (.fork (leaf 2301963) (leaf 2433035)))) (.fork (.fork (leaf 2433163) (leaf 2629643)) (.fork (leaf 2695179) (.fork (leaf 2695307) (leaf 2727947)))))) (.fork (.fork (.fork (.fork (leaf 3088395) (leaf 3285003)) (.fork (leaf 3285131) (.fork (leaf 3514507) (leaf 3678219)))) (.fork (.fork (leaf 3678347) (leaf 4071435)) (.fork (leaf 4071563) (.fork (leaf 17516593168) (leaf 18858770448))))) (.fork (.fork (.fork (leaf 19932512272) (leaf 20872036368)) (.fork (leaf 21543125008) (.fork (leaf 22079995920) (leaf 22348431376)))) (.fork (.fork (leaf 22482649104) (leaf 25301221392)) (.fork (leaf 32280543248) (.fork (leaf 33354285072) (leaf 33891155984))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34159591440) (leaf 2236563)) (.fork (leaf 2302099) (.fork (leaf 2433171) (leaf 2531475)))) (.fork (.fork (leaf 2629779) (leaf 2695315)) (.fork (leaf 2728083) (.fork (leaf 3088531) (leaf 3285139))))) (.fork (.fork (.fork (leaf 3580051) (leaf 3678355)) (.fork (leaf 3842195) (.fork (leaf 4071571) (leaf 4169875)))) (.fork (.fork (leaf 18321965080) (leaf 19127271448)) (.fork (leaf 19932577816) (.fork (leaf 20201013272) (leaf 20737884184)))))) (.fork (.fork (.fork (.fork (leaf 20872101912) (leaf 21543190552)) (.fork (leaf 22080061464) (.fork (leaf 22348496920) (leaf 22482714648)))) (.fork (.fork (leaf 23959109656) (leaf 24093327384)) (.fork (leaf 25301286936) (.fork (leaf 25703940120) (leaf 26911899672))))) (.fork (.fork (.fork (leaf 28925165592) (leaf 30133125144)) (.fork (leaf 31475302424) (.fork (leaf 32280608792) (leaf 33354350616)))) (.fork (.fork (leaf 33891221528) (leaf 34159656984)) (.fork (leaf 2236451) (.fork (leaf 2236579) (leaf 2301987))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2629667) (leaf 2695203))) (.fork (.fork (leaf 2727971) (leaf 3088419)) (.fork (leaf 3285027) (.fork (leaf 3285155) (leaf 3678243))))) (.fork (.fork (.fork (leaf 3678371) (leaf 4071459)) (.fork (leaf 4071587) (.fork (leaf 18322145326) (leaf 18859016238)))) (.fork (.fork (leaf 19932758062) (leaf 20738064430)) (.fork (leaf 21543370798) (.fork (leaf 22080241710) (leaf 25301467182)))))) (.fork (.fork (.fork (.fork (leaf 26912079918) (leaf 29327999022)) (.fork (leaf 30133305390) (.fork (leaf 32280789038) (leaf 33354530862)))) (.fork (.fork (leaf 34159837230) (leaf 18322194484)) (.fork (leaf 19932807220) (.fork (leaf 21543419956) (leaf 22080290868))))) (.fork (.fork (.fork (leaf 25301516340) (leaf 26912129076)) (.fork (leaf 28925394996) (.fork (leaf 30133354548) (leaf 32280838196)))) (.fork (.fork (leaf 33354580020) (leaf 34159886388)) (.fork (leaf 18322210870) (.fork (leaf 18859081782) (leaf 19932823606))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21543436342) (leaf 22080307254)) (.fork (leaf 22348742710) (.fork (leaf 22885613622) (leaf 26912145462)))) (.fork (.fork (leaf 28925411382) (leaf 30133370934)) (.fork (leaf 32280854582) (.fork (leaf 33354596406) (leaf 34159902774))))) (.fork (.fork (.fork (leaf 17516986432) (leaf 18322292800)) (.fork (leaf 18859163712) (.fork (leaf 19932905536) (leaf 21543518272)))) (.fork (.fork (leaf 22080389184) (leaf 23019913280)) (.fork (leaf 25301614656) (.fork (leaf 26912227392) (leaf 30133452864)))))) (.fork (.fork (.fork (.fork (leaf 32280936512) (leaf 33354678336)) (.fork (leaf 34159984704) (.fork (leaf 2236483) (leaf 2236611)))) (.fork (.fork (leaf 2302019) (leaf 2433091)) (.fork (leaf 2433219) (.fork (leaf 2629699) (leaf 2695235))))) (.fork (.fork (.fork (leaf 2728003) (leaf 2744387)) (.fork (leaf 3088451) (.fork (leaf 3285059) (leaf 3285187)))) (.fork (.fork (leaf 3678275) (leaf 3678403)) (.fork (leaf 3940419) (.fork (leaf 4071491) (leaf 4071619)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 18322407502) (leaf 18859278414)) (.fork (leaf 19933020238) (.fork (leaf 20738326606) (leaf 21543632974)))) (.fork (.fork (leaf 22080503886) (leaf 25301729358)) (.fork (leaf 26912342094) (.fork (leaf 29328261198) (leaf 30133567566))))) (.fork (.fork (.fork (leaf 31073091662) (leaf 32281051214)) (.fork (leaf 33354793038) (.fork (leaf 34160099406) (leaf 18322456660)))) (.fork (.fork (leaf 19933069396) (leaf 21543682132)) (.fork (leaf 22080553044) (.fork (leaf 26912391252) (leaf 30133616724)))))) (.fork (.fork (.fork (.fork (leaf 33354842196) (leaf 34160148564)) (.fork (leaf 18322473046) (.fork (leaf 19933085782) (leaf 22080569430)))) (.fork (.fork (leaf 26912407638) (leaf 28925673558)) (.fork (leaf 30133633110) (.fork (leaf 33354858582) (leaf 34160164950))))) (.fork (.fork (.fork (leaf 17517379696) (leaf 18322686064)) (.fork (leaf 18859556976) (.fork (leaf 19933298800) (leaf 20201734256)))) (.fork (.fork (leaf 20738605168) (leaf 21543911536)) (.fork (leaf 22080782448) (.fork (leaf 22349217904) (leaf 23020306544))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25302007920) (leaf 25704661104)) (.fork (leaf 26912620656) (.fork (leaf 27717927024) (leaf 28925886576)))) (.fork (.fork (leaf 30133846128) (leaf 31476023408)) (.fork (leaf 32281329776) (.fork (leaf 33355071600) (leaf 33891942512))))) (.fork (.fork (.fork (leaf 34160377968) (leaf 18322751608)) (.fork (leaf 19933364344) (.fork (leaf 21543977080) (leaf 22080847992)))) (.fork (.fork (leaf 26912686200) (leaf 30133911672)) (.fork (leaf 32281395320) (.fork (leaf 33355137144) (leaf 34160443512)))))) (.fork (.fork (.fork (.fork (leaf 17517478012) (leaf 18322784380)) (.fork (leaf 18859655292) (.fork (leaf 19262308476) (leaf 19933397116)))) (.fork (.fork (leaf 20872921212) (leaf 21544009852)) (.fork (leaf 22080880764) (.fork (leaf 22349316220) (leaf 22483533948))))) (.fork (.fork (.fork (leaf 23020404860) (leaf 25302106236)) (.fork (leaf 26912718972) (.fork (leaf 28925984892) (leaf 29328638076)))) (.fork (.fork (leaf 30133944444) (leaf 31610339452)) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,186104251986542214890497126556064026634,36348583872420101510567642270797838,337644682622688423273183280481670402063,337644439144631823594504201035474407441,26611551472501694385986224773140501,2535586541190792238241093783576,186104251986542214890497141950568992793,186104251986539797038821883895200616474,43974660955555465882030788471492635,4476666847251496850742612987932,26611551468874179003327384360587293,180786690887054981592196098807461842974,22717804197570936019325552790081568,43567507215594198805125342282715174,42512821916204311943080085215842343,32886730854116157514563312765433374896712696565804,36348583891762914624401709066096687,25151990491887668129870123727786033,329669314529127012267222960764056244274,40161567950068951842328705229721653,334986226631124635566015799560618381366,249914984625695158228618696732784169015,2177945403340812686520137377560824216293434,204715716399240931661029344854877540422,43567269502090665129625028923592776,28485177951596327080009,206045106198743160584691743550461382731,186104251986542214742670987781759832140,4753999269073820604872522731597,22717804196366732980586532435136591,3169205089899514502266808701008,334986226631124635566015735788138664017,204715715240452891677689824394535899218,140940972115,145237708884,297766625527204496884829708158133866581,337644439194149424428049649083057311832,41216362200273177183272971102195803,337644682622678749505226878858565652573,24989711405599679413259709092335711,147387617376,2951377208353343733151826251876,146314006629,139865002086,212692057483959033993285391561339703399,310729357443093595971653737,133428187243,3347527697054309484932488564844,129667797102,334985983202574757716887362800646361199,159516447083345077272912675471578501232,101030090274871637800221066389944143985,3288099320137791868688260272242,3288099321908733349556975439987,3268289863133344097525284802676,232140323415797669238149238,37929982867170267762811,1393956765137815488747451103605635253276798,2341300881777161219535163002824500014649471,212692057929625910616795628322530791554,39674790119581311752153971198857382,49820596900793306893735582552386587907449737669946232915923190,25962752021863400093065534578921722,20528264717921630841987060077302114,26123706422601350320484,2177964678688214697677821434983189379027306,265862476172014914599720371987679809946,24848740488296166911631796124582187411775075297631821831829889156569633202,220668399459944399538034935507264639434,1043086267029862464278298661540223629496501515646262614946754991060068322673376736722540564942,43162096766047774152942870219264463,18824304655741567259948039819170257,24989711368122979023220606944547283,370275087480189903253790678450199774083123733067986694452611944917,220668398816222833402478697478090789335,751328401830199965595201289394025873053751355124290008,2177966007916359039027399922791764577489369,766335105727460750770651079405090706870954628999549409,43242750948432238402841872903016931,180786690857339584946068513693184037348,149553809140661548850808225581613978089,61873980822817709363727590869100337615408095113630253840601579,1667573460871546674987692405866143235395160893731854259869653171313974578251010553,8220562065674969639655551238281473227127899415772129243187987159843735111953394275202702970667803311106953727]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1015838249927484567662916033835890700023073712344857895335909169948787616027040958790772501764196314871825628180059968988675474235008131995179276534821117486846972623804587997592131634244228847085901274211511277443011737823866406279105740890610348350986872642578574102374656007257747539488596297986272544231089157081305952344029578553915087340776356710842311828009314496443029887027964572790942184445128901832198200810196200529283951474286941811163242804069199511933185425702646250836123529235102047407081799657082567265569350311920750339968380894623061281622109118609260190114827184546948814169335172759345251467220575244463593114256496933175162200140023233762678292496235414876482125950652699118711214664138709190110159560365523744347923052958680587982556631019236876869949956705648462482088598779596703856161420409813300266174066244576947708341857296845033966270023307373879945045533519144583116681526586423209707307264910242417283030267702518044100249524916547803519515282131791707348241827179088703102517389024335722054419189617886220525114744823419565346458177030981245600447987254224417698778547275905853958773681319695140775983848899718800301261426583395322623245828421758933536208077070256492809743537694717968189226248488228247899486165739621148807055809485994175297675036643451802137285079593995175736557411394203667035390790293970681735939574831374295339163537712138538570395256318640601977303251372663625964180230273345963470824051460790950175771535123593471384868048491985763249859659571068866473731810399048314425142206142614693489131806662667134619350849131599682146290547294398849920199420100289510964339891440969142405452048885345664146936106317013204804624143903301710229778039278437419648704578353898229672818900183803656532407635349080376646826138584257573361785667425012121301844778850957456340314291397972335356867646794032964103267581076415917524555784481012192220668980431986027713607200343235797390949584737550154719833907680228093577092636569065249217445258949167214810549645164182075687099103810354084277935428188388395318658622275326498687055515898400165415876612618270540785320192076398526689480808577350573115583060684070962691078111835174713602408258702415407661307267199966725873416767953442691366710890813242954445351027818181432407787122357136985155979573861905322931338882506378642556804887042102062440087290887515957664886011732809535188759128109483999900334316020987540772644976422590324368080624636092155536419804261139715061213134119405800152782056499125850125003373936287353399375159244527968931303702745744271465452561193867100677220338099535540026115520903504210979820794312797313861867600257664377710073699134522423547148800908366822177926091252681365288498813453527295967295556201001806859360851357269209017012850187753521666574806617066121794770442154726322320937368715930851101265494622852489669551901751246115785602235854303244611607136540185389473036032060808915433977454642551300201172261575313812205301995063370734255346946105404257919781259240852904314733185757809747876857908834612893565822438865428487682776199968313325994510308376190365891274281205237762473826369203022082645383475415668027751952944815916515994034503312980626172097092701653150588285568007063551056493627712987071887988143196925460902)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [337644439144637868223602263186231661142,3723878398533908730527130325599,204715715329584574506237204186199102050,265862476172014914599720371986606068323,212690516010896621932307325074059301479,542082212367860933705703733226931266649423983304790053953828450372734064607326743467449383910881493291625,2911758290802637286683556647530,2341300877963929563555027474510490168103531,22717804197572706780649241734025836,40242836246231324739646833957540462,4437082994599965164110731022959,36348465030176330186136438178845297,2341300881777161219535163002771723456516722,25962752089563983807211123655053940,22068687848796335998934887491474039,41657524977320113908159717963498964063937754141307,2795589178279578608735842149644263346977369473755260228220,3961659608259324773984574608004,42594189297145527381072347183256198,365493630800181551136541744254440640135440444618668157776478805280417025135244,127618220568187833417452039377167061647,4575714140242945341170752361104,10750222452091519372364627937767334593361089175,329669314529129430118844100839923421849,18256317950211226073081385088455323,2177964678688214697677821434996383518560924,256314706386364248303080093,1377612577376640258427085588218072082551458,258732558061622304208327331,11106996269626630678731362891016902063950140071,329669314529127012267078770800868201128,44542568424457712653901311507501738,2753282619418823563321563878059,19310735824332138836455026089267885,712435287729577842230878858640614060356030223094125234,914780032049367663205597321200357838721721,305891440483350203073303226,23447356888771741744569669006987965,160190229542621812932054165234733814464,372204367044940739490769006057225261763,17841908446492996245775707139115049466559206090,38032207387575934365326656611759540163010735490847132280732550559311330638270416477703149168033598833439184032463,16714210981492461002214066117612243,999813279286761791826310117152228161210990778504024790,914780033428878521755695561808149865861850,914780033428878536263248119037070944768732,218009618434841479800169116966624727774,4068674409649678612566811542564982044198452489264278137575801725833069749167493856,2373977959347879584934389398718513078211302,26611551472501694331934218119287527,297766625646085427020323639033352065768,148460835561,220046932698750865074033401,41216362196644038415060470910030586,3723869935167475475813290906366,24015571422417713554258430401975042,757356367965245808757908462796426690710650984229245704,26936099741556029352577140663915276,30506011848043777960030392468935438,4039031637455250198411038795330768811116658135583882014419834912650072873306985232,32453915510862602248077773164024594,25962752096817538833002882751959829,42837340469862738669863241236419355,5268800961895575607762986799902,5189572799381311270169442849567,43486615319706200879726026239841056,4061263718588814907932364424452436889424485972639685002715410768779592194197852965,4090906493433567853960798596614660993834923088714088987109511910285617955385676582,45110475893359959425771834543510316,45434994447018386152554990564086573,138791326510,138792375087,138791981873,138792244018,41944676733798531495709248820712243,41944914447302065171209562179834676,139863954230,139865789239,139866313528,139867099961,42269195287456958222492404841288506,145239020347,145236661052,145238233917,145238627134,145238758207,145238889280,145239282497,145239806786,4009388859960172720509943198240533835377578257115470168787599442821018226791846723,4009388862610497252382604623168544706706221019509478030025733771144047112119161668,43893452030941640426186517068976965,44218049870799285927118155486925639,44217673442718436314202398311977800,140937827146,140938351435,140939400012,140939727693,42593713841115384949275560861864782,142011306832,142012093265,142013141842,42918232394773811676058716882441043,5239090400952726481165407818580,143085310805,143086883670,143085048663,143085179738,143085572955,143086949212,143087014749,143087276894,143087539039,43242988661935772078342186262139744,144159052641,144158790498,144159314788,144159576933,144160363366,147385389927,147386438504,147385914217,147383948138,147384341355,147385324396,147385521005,147387093871,148458673008,148457952113,148461097842,148458935155,148457886581,4098317184494431558595245714727206148608889605338682121969902867339095510355317622,44867086978116139380684467528078199,44867007691916920606535985130705784,149531693945,149534315386,149533397883,149533856636,4127959961989509036496341311817441124347969483807093967602138337168150156870456189,150607008638,150605435775,4157602734183937450652114059051654357429763837487490090758105150351147032730964864,4157602736834261982524775483979665228758406599881497951996239478674175918058279809,42269848960903835281478738002482050,42594367514562262008261894023058307,42918886068220688735045050043634564,43243404621879115461828206064210821,43567923175537542188611362084787078,95715125482267576583578257244383515527,159518069715737120298897820064782914440,127616597381139409817474135336864093065,167493437809288859307717168816780907402,41945350216704183943947613135672203,43243424431337890851080237217977228,103692116287458867488220423915234005901,167495547179919074989890221588357780366,43163225779453746131677400647472015,151544324373458365521513712977047196560,152873552389052739874658866889665287057,159525209876696388606557190382930498450,19148456740462739700920826275926931,44217990394058842542234905365320596,44867027501375695995801217406473109,44542588233916488025066368329192342,25963197756440607443559670334100375,23366871025121762210432779341534104,3216460015144584976660872383271098135675670922594377266200691448234136374904918937,26936753373896771997326899487871898,28291909336290169631137137718797780413857915054034933851180105157100134433906520003483,28291909336290169631133846709683138001773605115669819150170139685368867274179822785436,36672854840490146402280107889759133,26936753365434291260024493385880478,2931520601028285667213412930463,37159692081219339868212979138925472,26936753373896771997313700248064929,26936753373896771997326893313594274,3169281252668908119266956415907,3169281252668872081673844429732,2852329916837526664636671988645,4437086614293784211702045217702,4437086614293820249297304687527,4417277155666058993050818909096,3723878398533908730527935632297,3723878398533872701730916668330,3723869935610413541557664486315,4417277155518394959670354580396,2674044787859293618926168249261,216680227991626147812073671582868935598,4753961791930654664802058638255,4753999269073784576075503768496,3941850147122770305940413682609,3307908780684068547398021354418,3307908780684086572792720855987,2753282622960706511864854680500,2852329916837526664636671726517,2733473164185317259833700914102,4991683760158784831759117456311,4991683760158820860556136420280,4357848779192263241168394654649,4357781079346364821934611108794,4357848780225334956889704502203,3723878398533908756920509666236,2931567749578026538715247285181,2931509719957967308410813944766,3248480404358026903089242706879,3248480404358026903088705835968,3347527697054273456135469601729,4991683760158820886948710454210,4991683760158820886944415486915,4991683760158820886948711502788,4575694797429831507103957062597,3288099321908733349558586053574,3288099321908679299764377228231,3684259481425906158219733636040,4753999269073820613670764811209,4753999269073820613670763238346,4575714142308998702820921643979,4575714142308998702819847902156,4753999269073820613668615754701,4892646137688395506226247963598,4971874301383395579727426819023,3446574990340905884941785371600,3882421773158037992859834127313,4734189810298395324043813131218,4833217761362263787724288037843,4833208089955706870690890388436,3684259480983130226464554357717,4437086614293820240499064181718,4437086614293820249297305211863,4437086614293820249295157203928,3803107770416750586911036281817,3169281252668908119269104423898,3307908780684086572791647114203,3307908780684086572792722691036,2674006099871630507778622297053,2931567749577900431328611144670,2931567749578026538715785073631,2931567749578026538715784156128,2931567748397308810611199841249,3248480404358026903089244672994,3248461060364195340917863093219,3248480403177309174984658392036,3248480404357900795702069695461,4476647504438383016675817690086,280485769175771769356346497237945357287,2931530272877618485211369182184,4753981135186490356633856152553,4753981135186526394226968138730,40891843652658051479112226904380395,40891873368057206489992163032306668,40891873368057206489992155247580141,26936109643868155703786464212030446,25962752096817538851015082238055407,48414526189896037898289325437664942430953997153452260279981040,30506011848043777960030392737829873,30506011848043777960030395153748978,4549711394572603867728902718383357571207631860,26611551472501989533895802172478454,26611551472501989515868194491077623,310727142518753657482908664,999812544253998590460794385441513639343217746919920633,2931643918988356115240302416890,26936753373896771997313703469290492,4313876172781945328440496523202585359610261792650858913925567343006719]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 196745246664160968479741714061005404035892279630077052273592590050451854417026073022451959010555019102086526811530240376236501518184690158673250045179969305734431586710709967566127914095329758741642305920948951059049604546246779307598858794090043453472130385637008624566844285711840095008667265291154298400854379849246235706444418755513574863759028935940317015540912986960959127752123885806712582845184094382232770687386494062394293133868350677902181447324802552211767167850440067288257260025728601466267611738174151243076460867256013202308580305355408250746989698367184931166299358113532790454017011866264109936273653569090146416029086671157650385650075949234699337211249907111280589779785134109225424021799558291604961911799050355980340720713321559408598929926774413516979714651292868891187837844881466924492576963109766944315009437025031584919178596000931889636910945766669893706647029396663818963810881959702854682206849393329379697910833115784442011233827790685294255965699902143827012268117820792866850433685165464185844513659628747583567439112781333203946366336065997370786771882580162894872253304246248284750684440327812668095231469896052087116825653267746596915691008709209094563357695190466485036854330991736260261783934462388816702170010896459958346572645797319254270094785005009090301629302924833271793070477395161798861933908786350691147379709266605928761941972547846327085913856242947733566868775249823403304035286000823788189495434286518078290207941209522781466104964289148461531992047905957949321192005288970829953061375615376626007584199298305298863937701216332785296136892076773063000463712517108084118354466497014858378373401803498899264385181502150014261811884558632732728041996575583947414307481033565738737471010155467975628288886777452459406250595289761665907620287391351087916185235429397343119668038922554812067484305222174160171101839469737950468944897673238251078785293772332460677526605433265709602677841143918544414660808156741118354028484730261959856848050768523926068528417579408523511054468228239211177048391645986332585148569778114515327139497093348306891593623979639656405139187921208242465833151325152881407512750908720100841317750619591573135169572947621387771527284824080313033590818657193147289987305423776015864448669307878450325561178832177416348723954905027475855080856244909094819362260916364081681364931684389271176856539614652563152549480070028320254033948498185191362759509127251020930491044915041517884977828826679147672414706343959323606785349808443052952891200663404760832610790331616923291218167189995783794984947351727218225257011221663876993042972118184390310416388867351775069760164833277182848786964569134881764648320197379473778604280674010915115443176937942447092302865713335223051284639394725670095479085934966514173324741413652835627449996585073780907287055307121258905836572080412093441331927305351743281339323027593342495003003967816055592450616287321428067675413548922792866033041805077145919604376129703228051361106102278049866065667936920893441601783556031994925426481532490758495053329108857819941836782086321380953495787841022171987261462876926393105154801074777400766024647766334516885985374045082840844344537467375745542537226556205941323723571741997767809931281507620312288161693068883057330642061585447875797128113289138315943625633019130596320823697957383879666833509965020811908963796331825088549315612345543555020377267245540965068490418696936686116595988389173501963850664169401632344445393806081435925464831887445114980302810195910405347761418309094004642262260180129058930203603837548490314897172041047984322648845106535418086543136891556536097946095843757140520218393587402236298136227307232186982346554016508354185760075497907966199490342641067643339726823900348931652849744123518408056003309064149964652797511528779193881322317250694909738808457178700298205337540611737240009130027376639647946835048946161168389409291832040806542996318327642762112659020933184370973152004673611185546083701242364305552592596693917244037912375313760498462288662891726532678493223040576749949813885828598124)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4242450562759657111378152362174568001466306203283219846146,354244615838900883189965544579389297668,2896650335649181557428597256690425469670405,38944771949623418457329287430149126,24015403025096113002293316307948552,34238985495089327314007140776121353,285803330275256584802972368094839116810,10544766670267242386942714080437423178983288814222006817803,26936753373896771997313699174061070,7239232804119049745371730425634590856876680098575943128531986326590488,33269872382680344842707342866612511452924887965756441190608678650811679298776506602522,91714892801540740355956259979051239932860737852446,30506011840787713996911619969029151,265863855375867962913309200399693517856,372203474579307724337596985681841820706,3479275619725248328983523385117586881175983140,12163171762660447947238513916862617852124649401321390511238,38944762012251852933385782236812423,329669314529127008725412001644814013576,1225154777422518482705378973963418732336269,297767842154864437379453350276672951438,253903155390880393487528392234463106207,1383034495207391056288452791860399761527978,38944762046103104066194100110496995,212690516020836410021178806148493481198,212690516020761455292052988652118086895,285799435577226783487580343066581996784,337644439134734347909319220987038668017,1341079759840499971006083916684386130050996685400184237,22658934746913373379651392106468664185247765955,25513108720202808276324817700291690647771302769119078990026198,112906035537973433147456817108931357579315136774338425715239719297746120110405539344782822,849445816059123958796401291844090178442729,1017796326450756385323303527610906519970856638473639404,981964246628626866385663904108311664407426364615354393647997450601265013705369804887682029038,21410109336719332861214943151164139838624241136,28051730489662232653193621668849379621526468059476009709337097653717833206,8044271479738731635135584898144803504789402123413191196904456404865658679091575550738268002817531,3961659608259324773984574412284,33330580770183872330949495340618861385099568954600641797587112326518269690492486981117,291386100670714611376068094,249905249059177049409253694741084378623]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 10881289944889706426369270901853650711863424620024108466124037190865028301531318088513861981265978991029144109558362268342675544237365021316833497262828570610870231678139415078108459988171435668421184719739091915283775117054492338199888282043681209866879908239527958940116441896654559572470166715655057972573740841452784923684354518621153462466665839352750528027114565717052862711256623457955526314189693476885164507374294427877764293859523623536148514788153908659308061136714390841921065415412528861761594920869201964950599061997914266750320884193909913728634823385629532321111266821307414311897110525225226722928356510499912555755775109281332307795069860979789299551034987782238877213555054791077584714909419374420617978178694161538361109619340899353433755922793035058341362136083625721063911347224173023167162916134006515778838345612643741973317583029552340959509194146632722531590680924391411719323146446251117010335350384801875553156178259931762051567031470975324064512805825292481252069813608042999035111749167701331383806123561732929276828753242784015533396465878521190700137804446458228326096048786425818077003524895435620115507375286920697612539095638395485992333151277790651566079796430314029057926193906633300336036955343133370436719200796142646896257168178561709110406725321284279153433646259612703711351961686763592335499498794833418591137487439406425974874458022852204163504422009478131596036859298391427123736028398989377254677419384613636004950785448589190885611921899630321259534841297721206283493973620821426648612413050901596628135619482899331295318768363929940089797496888588039722968990072890319030005406428321270926955273426545808276543728645812811291620586511549410596510010471326073746999190517545074527495965871384327825212792302161154502063533786776126916208161509039114855069783311391615958542088685119947402900192493093673311718673214796551493774738550152939672024173212745704779898320380751480235215540890130054394320757886220202214837625912645556671864329518189607239802971936484882507295818719930942737305694079636271286901870018108596495881517181109787220548577900661525743677603396084725875220823765972673053332588206490874975948717589846192258375693090108599471364622628972896872774006672402870714483701633052739165479118345208141847827285871506747084714837386718464604514088108917662673110257816273289950865938525302688900750101439114334237014115962072997492574614723253005643577032309757574693163552684769854527385068800719751112745202433744773424274514714025142712466769777870987361909762094086631281831176338997467147884183424735162801832863376111192234769554761083580136376962812927938620596823439677001751288231786130799640939832936721324200710614549636678676383078359535685918938505346830475007865155327029981117687451648213022478195486939002900048947506620178775639909170772732535126179946792087332067414947551781762770725825383494997064911027261647187025298539462700274064421220828168546409975421357929)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [34887626399937359663845067264857730,34059081604768520732544293555677680975090471519245194118056541980170358797444440168069,568963797548903444862428815940454273330009148657589928688431766069262633424033746602960838193013430785703,38944762046103104012139907586725563,4660951429520617020313016981734406896139029969168629763486880690746329793839224203694104649128941785417094927,220046932590523715590821670,4660951429520617020313016981734402372678977227482280214766948377362310799968670266480749030257474135614658360,311559842900667345337922498710118069257976133520262295308403759708534493310354809356250667077024558246460450715244374,1200572361655737634293576542711104159371057440115765665904452631894132996470531654062362460396761414768486,15831055550558522819331712382113867603812019799602295937681744225943324339435389110096966659235778689406585104352122848874811753530637521772552825722114724442790390978427590605,1677031144686099795064038543006562897467347,1200647551436826388172834175932883131610058249187459831045110407442177581662905809939656904722245675718618,18221220109740297430483243001172934651874739296867711083797206066445460277337805017932536046559544748601801300564672819190672277774316853848845933304671272118009860740377786638451616094201,59392637526913741318036043918047632937234460286261347681284513935517123019759748960559151462872368874269190297970612636619807632246573362652302270959011456090445823]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 51479691202653708441110176154958664036225832400049639292613290067061424248598442719841347179397994908132212446963992893572521620904925752568734144218685077453942309543432701377321387653603702443139432804416619656584375837321131160754476460684890202466207550835426669375015829417942973438189830165650384171659549181255130817167586958250032055354586322936344359227049583305334207668970605760102334380169296630047224945584396353502288804770995356442091288819411811532761238180556270220516399861985170698609289693274071868632823498230264399391896566259602705706928296548825828830563840868642749956266380966692088184232416638397422474660859823311631733981485666476893636644718841888191024385338804836634941049045329953533285675690196020406225679624205725260976002227904104944674849802693917089014381161480989926311574186356053454041352964556368069504569968261210269662439258546105738052527896236842648919118791429608776561136695774028107496591195708693471541273851620785791323318980470678054616511878503374293567804667636899114894454384099044322300356133988271515717152202688334372863851534277968195836854178729373757088982815692401544163855312085257301193589516698098289630690944742727642218153927227086006672573498198435791859886255096632868443586405056239124100393747281683858776914667538816142012695621033310372999753773196036156197552473932741944141432874937663261319749034908357396980299240002445261644739241187012105325213932164643205091865958791722374027018955308325583756703461984273524507807984523573590221455540195027052110832174012900516671045986342200481872243928521579541008480457060113629874100747955064244042361569824226882904682063658299040970180983587341063748201142213719296985394670821742005161766735731818970383650076521173209429361937953269234009899333103038266474241192416899159090645649410924666965514665882582738837562136366211120420740118973294843588860218715882139384281288518255554407809275598970277715901947951566266744115842789064349538143734729141312553081498205399150134693670795174480624349493747282959528386522704078989457552253893846635015429099275545420300357152712437736527194312986341236812740357792292407732250136813539546288800303637942903868259285725955170692122442530822677323916210012872883034338971366454877596099646732665757242518235235203113432167091591094103111757827715895539901258063709049654501555735058709423315019247329792472543551124884558077047781078390965613388849492796497794490493903592571716005752493559309925578654606634770884646306678966323842496425732444435462324596149443140561784729230375722883318220363388893882249269268419521679613899557668478377458858135087457230489073360761895024448519556532179103973915387034573700140067996303540026113399774224770288043987510698966593932826354813338973649551748080166385678082640096920845)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [568963797548903444862428830778125289633664212138204715716946650431477187230592317629026965442032186792015,1341079759528382104999911124498852189135359725388961875,25962752021863695313050305719441494,38944762046106646003185838929746011,26936109645077081523396694264649822,26611383109028836191610010159290465,337644439194149425165919412031439378537,34888101768912445249923409650325610,265862475865002155865607695309296113776,2918337352985941592883281858904180409833585,403201357962398565412646425638246507682251031331961621195288993772410213019828596026910411749226973632644,34887626399937359663633959152490629,337644682622694467902191211262225815687,27748455804794756830026510030837897,119642852593485592177578670568088803467,180786690887019922300633359198328101005,24014927634359181999515117696555151,40891873368057206490011954241607824,3312783653758803020714401577356278253060948791760984396764356945752441724205308049,126333763054438302354242129353821262263050861807749245872447023462142180066840104190384274,353595011675925481313622101479824365715,2931567749430452586125570873493,24015403004543931401038843735185558,365493630800181551136664343897709911244109112380840182511168304410191713310871,914780032049367674085929697732020411078809,36348613616830967308897256181635231,36348613616830967416983647238527137,2901980534962489597410538748409165874567330,337644682622678750243096641806947719331,337644682622688421649509459045432301733,212690516020836418285482280756957943974,36348613611995264138558121526696103,107672989922924603427946649144337168615704443799778809363175597,2765985240045063563448456260643141984327854,1355834505569657065274676961675938170673327,2931567750906282192812317612208,3248480404210543035688134416561,180786690857339584945564070951157766322,36348613611995263976402144514283700,25962128096456822748526503732975798,329669314529127008725411999445253888188,25962742118343085792008941171906804,1484762178059136712309389044516303180361157172960598288,231612120100745943384731628594536896973854588572984901791430847592799505258904,15421794626965868928076945675380717669813499408709698135837840938401641753736982403495,21294430418506025563926754528953613848204040479716355069811122,126335341524779948670187721110072220591996479330141507918015771928653735079362605709629875,126335341524803469932448615858645801805217511972513852560137397056347649290628332639066556,126335341524781758915716619072003882245528382989791364438012589450590250993626848927259077,1213337483377548258179911623269606850425344581595256300939451358616011,312791456391284436723148129484563954992522526593360245831192714167586920690195032808235921899250017463112252394674687]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 837396412479803415032093858091417160652393622307229630738003461768544835374913747989481136363737846780124792761748251353733799361140812212402968880918717272225344785588943002878903230699467757347192584858803620570510936028809622112677608244869055054909203217685003435801820488847711346126631448736686571722215622710637768843555099824387687362565532302450271641232237053330851695397271652040509742873731415509030621681219940400407866923268052564366263488415204667430873342199302733391301360298834819950159384270570591081989872791583900790369784714248836439829371887837035567524980841650444321932538913643213105880546458838022539620737272310139595968060591420131825025277321196109083822273399139148479921392463381782850433147788427789521457206562568321148396836731484605155857269418193960414989556528637143016367535045219319789861160737597247831310821802872002816598415370718446425503938521865827651661821381306351559388897566985784213194801459325638281172293693882885327488302711586771889494741555219119005024802977221584944951458009343841352119315160562470199935694797082591179191690428058340497192675790996766900004355901773878346456523000120559044194992594898597462407918808377910795053966521460305282679596496094755282304158593715071889974542929033379372170526428006940559492570986193119622752464944984420890750961824348524373312356685256776196576995424807621496958482652161300744401147648597044980627252964729283340901959573898561097659432422873972248895088224339366991704429715149437673102730737280598914090262497343516448902480430482976266267108666028009073975669584775824641799566473670191750070843426941204421680361772471937054047669508939265808144468210920658410077410536925938613214905853309363304388701339121416311278528748524444223698872296918250086478263031784954655862950728293443934756641384057324062214473598700958825132093450315814054948304328786431228431550871264118810698337902768459502420333490310699117837305184371905193612633499752331082398773374932127434345998193534453197219490560458499478855432270053514966923674035416013606154619368717533959605022824357047275839138213134287027721816691750271451937309304493374753155164632543776628758961169953842460934594746523682187905280332182916210876074481669843218275605018516986500178713690647822761260571560099977575537692313403762345995089307261357184202961831228140999026525842305996640155398799479675303310435586410831205372198451774622620796611517433510467839744924890141010822323723632498319946591092283123097805422418936718605538091457967296835891366406995436269998405046225742904846056320025792232317529442676314243215778284950806702422345862332666248256840134417035328656838660102655352677106105295101376528548729845971590500698745065501628988611957422474881217899970777839453464599337432919752786581827959976467321405357764883216883999158863826002104624850009254371004334165058369681124508227243716675757188680125545089886763329491132939322180044930192438674870901851270889857660595867432387764)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [329669314647975300667699457731209992780,329669071219445975590522201567422585421,26611393006504373730557868005104206,329669071219445975590828439737497819728,204715715527663444600999124053932513927,1034939117892732813243817368548172643624371503115155568175768363209312706329049441742239144750,11330096293040006539402480719477573655202962223,38944762012252443247225932884712240,3248480404358008888690196355890,156864157617870762744337563727712852788,44867176101329992963947236874853173,5358087406120805716087221328694,397739251164516792961964857,1030085803425866628615685380924,11683460271360928952060639893887807,26349307153877447662041062120300824516696540927506832652066857407759732943632863632192,138253991962742876746046859520825105218,10794867515916378994874088363897275330103155523,354245183993966258135752028319805184837,26449272401930184010181749831211846,289791500574969112473386972039515609927,346274602856128796585338645801834027850,14553057728640608846943731121349791072638366434087297042031717147188578602599575974734772684757836,249905249059174629048298761330619095886,2765985240045132897769147393483157471632207,362234832558000212017263669949102103377,25962128096455789640779783964760915,40891873368057206489989958640245593,186104251986539796595883853344057596763,36348583901434321181318742463748958,181245383063859461870383145730450198027520330603362,24015403000916416018380011912567651,26611551471292030570492455897832293,3169205089899388377286107470695,180786690857339584946068513695331818344,22068687852419423748623281525496684,2700646372324623240917706738804126041774959,2955855452891219284331233362420004831600162777672591408931316236457354744110387159403171609591904037714432235708967110753208053635956,42090544034732784305106650596962344783781367223638403182173988652177152168802014745036764334897919074335771958133,3723877189608053087101741964151,24016086405474498940258565040118649,8478221253777267206093351883146630296570851353522643373119046178575630655506150959611174392535930,372203474579310141894088338353777875836,24015403015424706445376282910923645,42090544034732784305106650596962344783781367223638403182173988652177152217802675581651897028256858679619119848318,4437078158896686718790319643521,2700651024622568841397317967286723029670786,1287202962679106736687261877917840783126101621098421124,24014927634359181999515119844039558,344805736732530969027433681690315528468736960296045813680521875000558677348197518519650847864195115238311604468685704,25962752021862366931282223063636875,26936109645077081469344695127153548,24015571422416532836517127920327567,30506011848043777401511467148942225,196739779833647096794409754901029821331,206045106139284562441307294615890336661,24015095995414188626730668753361814,353584951561122601090581810463697345432,25962752089563983933305310782462873,25963197680277837977869680838187931,186104251956814728986137381747525163932,30505942512518736502702754286443422,329669314529129430709572300759698512799,269408099157033899893044085076450046244453651451059105,42090544034732784305106650596962344783781367223638403182173988652177152163357496874301748919483889326630461610916,26611551472501694331934220267068325,3453602213902608597550518397178117431857129530721413470479752641619749389613702054,350936555684355638941192705867319155624,329669314647975301553575556216891382697,27098557110553226165562959485934506,24015403004542750683297541253536684,42090544034732784305106650596962344783781367223638403182173988652177152168802014745036758289530915209446913317807,24014927634358739277657348667317168,24014927634359919941346655232826289,354245183993957794326849152608494525363,180789044280397931634582743388680100789,25962752096817538760938691644267449,212690516010925636152086164764332399548,10544455382109076673905891772342315600013887060792345631677,3307908780684068547398826662847,30505942510100884899502292956060609,289791500574969112473224703885473127363,566724052840112661798695573364234709050574326583952871506011404408347713381281282908264921915362779634628,186104251976621769614199040996070923205,42090544034732784305106650596962344783781367223638403182173985659021798915118819871040522429574516318208516004807,227315350279731086245170045999448267721,354245183993957793293813470082250152907,346274602856122751956330644648507907020,359053624936848659371367375,41468604950067456089044,25962128092829455029901055595912150,455767690506018993347861465,2703702151933648721566110948314,24015403004542750683273349849848795,26611551472500956462171267321207772,167502038204720104756529083238304881630,25962752021862366931282220647488480,24014917728420573355390289171454947,627197981398296122329036155297791135069450247639989900323360855470763033500327642103912023899152771554278,7552976174660364912564403182263224806568370985550567709671,4437082995780556760637812775913,2765985240045063544105643363012635304303594,2931567749135250637747737107436,30506011848043777960030392468413421,38944762046103104012124512275962862,28315135193648142646317009315634159,22068687851210498055109441380162545,30506001937269170889537466087021554,59463573672597853981112356173369148333886686391015804340804595,181245383063859461870531700954049100557894309813236,2986071227274720587758683976310172795222191059919085732509319254921192251420003817887133468866818322304766288219552717815,2931588303825807262225699216376,24015403025095965428340726094666746,40242836246231619959596413208763388,36348613544294975410161736666749950,2901971892952276043554826052449351789288447]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 130961563795861658928952729168050225130143086373558886188225715763328711600749697226937131947775074755005507369166317284733665116516082329657513754463846116163396462877227002079832547632910816799233457062157769333125726852861893393228133083023169041365102217643921112410714726563517122279420297577803828331272211623812280762643246047692056869399975759015318598520869468217070887440106770671586898175486568340156369507736596761701046857904383197995787026148800839953496664541921735698135967849150587027590722430678321004102947250070471024563185437969389586518995043826964626913081796419791795785719003837810933373425827193660061896387682504199303810066740816882083393061599274826748176875801871521323696396850465300623970431904128457997429882580226427784521714471204444981399932597267872410715920315505285156899329577741672052705355657150231005057113707115097440171522557968490955901652455548816343040690393512348050678802838834628687060591720489014115735476951219546311737295801310234442061969049268951196856560032996933464716544770959232691685101054774926411815822980655980107611418397777792543086165816124933429641080211632915989377476603444065850849239611547669217776932590264929258509446109668766091893266247580433116489827718614951763508405396038464142087409557333264505087969346203580157835467366852326622775828834133751991321233669630036397143573860103424783931751765096629888558451660190593201358850453647347035862841242102155870683675048264346406381199566643391714136579986137835696524970009318443526453158706713102849909046294253218227755647993058444879617543755838839196861454498198121393356871016822678263056365512221071334298564768389745995581177688840006924376434928673464965270577621943405449094052484955061816418214964755257712204787147350194265086155975156981073790715926270169916028835914162456848571349802988905077241828525761638392839849883615307348936116909507173523322249256414695069068177413744362713026239118199677980117384825319374078681341720614924986972771215531812881950551862523869660638613024107252797572758677021415474509410880083524113807661598401846395324975820989767624187380206043368550225057139970813956095158881903540085633865931024564223115564581422980021807742414128849167737275624557489081802953414850904693305491224536862101433079899952831151554831883231409217037784672357282007979085372307288939290712562477082125829577727423688572073623589302266633236401513428599863637455654621827681513707810071152281372890860446053035680382942518912021871708537254131755155382792745872597230072998236682596737695069113365830359111358304299586759791768011744495381123665636033996564581752806139136489394514194197967177043390230288100126962205291552016800325567377693348404717514662899151689835844930575872974081143179329903086883690560781908943813985734871497308936432101793027569630985113061384656950943392027072826309865130096527302652713019091213065645065457965487940038293212619180713662815360441156168985066360963863394734236329590816549851530740927442896244660789264041927438851841443709270620517569882723490711833305263923974301926344484622342720935353803716647225963058808957456911083208995409385163185367219029552049549938721287104860207193958629543704517336339286721694931572480218680248453102162398156734384309005)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [112497825749077833014131803464053098886557636612058702289574913,329669314529122176121204561909292473346,4991683760158820860555331116037,38944762031595994230822947792100358,24015571418791378817263514471898119,116933333969600480352173641170382078465030152789000,40242836246230291289558373325347849,3169272790188170816862733474827,329669314529127012267511116365095771149,14274088619335996136739944808491782799710493713,30506011840787713996911622384950290,24015571384941455868053897580420116,40242806545342525758679089252146199,265865153450081387399248813215248292890,40242766921589419978316412020595740,181244044981035924937849545678570439377933604232225,12163171760102820245245635681879368058920333613897967115298,265862475835275876673440246468148993060,26611551471292030678585444024491045,24015403025097441221909818387504167,354244615838900884223001227105633672232,153394307911152861247107725707177610781617667155880028325296904725258324662550341021204482565975055405,4753995645838190659735691205678,24015571384942784033627204668398639,25962762000337853134059480454011952,328339924254255808404971902993546058801,212690516010925636151978054180261370931,30506011848043777960030401059363892,42269383506330724808859309045881914,30506001937267399876005604162313275,2814859608156330734713433710568200143477820,365738052524365536108956921743516823302685571783480567410716845933587475343880630818716671209159143958778113083677766,150928844989036553394220480355855795114001985192227906441545787823254487981389143517818048419187694670,30506011848043777960023795399171151,42269383506330724898931301593291865,82974762285909917380123772812540904846162229040029571355804065104707326066316109383127926952993540372672322575527,23366286704125035495188702297234623,297771169094032545185403040914424339708,5449921675937105244202289167206343034115952196446963456889662417445627067222292442368738056431631960123743591,1617090934604280951630382024084050654895473,359057019408000589192338804,150935252950144316428046733300021187285659050994129907837637378518096823887348249770468621671229332857,33512705994208560976572275604965451316255188820637958630765155202029042334427157667240,44645758364790714857050405486269143469566109836850655201503521229204195582686843239944764012215867260226485984687,186104251986504738041974677508349730224,43832616757769814875569,44645758369276766894803676302552547091985165097579722405511971257898265038884312363249950835266728369580253748658,343610791803286033674377261040223231412,12775771861571427364860035642045443775779006548485790080441,2548231774389626041911858796665602310970814,150937255450213702907167762523423822070404403567739552648259844544193739864910413537496584455804198336,346274602856122754465285997056611229121,44645758369276766894803676302552547091985165097579719593272305110217940095933056794252434619343703165726632287719,509581736644111387829849944435017353115426109072205371493844052800015456121368689150637574998833942773948242506950617064649616798446835865028870530600057647456659283455]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 54093343700379727405327689543488562239843696536941517710004374917121887941792379588331312482175713066757531274725320588044401510598194013684020690729234303698618524438684644955715125899484176187944864109488976258091851382719595755764415323535994112604730238035173335384238051211159432398675962611374273853787292352123380630863564388549269019740296532864357043832609453780198654079701571123615926784781203274091644846892055172242619457766916784849140071387256649967360923514876571782013671105198733801165927608168207543272709947558595304054887074399991073051523598466890148333571721340659204535774479473766687769727010821894036398515724592328777321074928517005006068447120271153612667061727646263095469149141821807190153256248087206775729903013162176248953918324297788063212449656655104807085485059325267623371219848414226953143305751429300058568098877308393438261015852839205665015211875805367331642321329493432111062925989165774823302498600438743572168227689706800526479381854769406689770599276802934493059677990687985042104817637197009980245532911545000901755031477724821248862504794736617979418407777934066931948353260450404833990343753002165301100429253551873993882930319843254006533948155532834731790305993648690088160534389142320692308309460560799069427302640004691957740510312639281620837162125312594249407096351575760367385452786499897710608814490290356685199494028539536756278659976135469068199601978871026846091894298486810380856360585289857078847222613045727795414712648481046867185394906581420916028456626342633297548080243694657441353353789389800194371732246777063480161621475209552975215955256475237857561778082932450656899681929697910502243727068166413570990213733390663790649114538508500670959192477969132053548098094373695778727437729294454738606683971764195972436223990350617669052945287890737252949136423488635911555092722334222672432790111979785438338516772980221103575888572258328712906642574053343723889176253271919912429210907250694615066832911410438388701016040853602502149453903652492997861922465858012723613358670986371514883409113719114726412881217114577263253761276000339921988512914651058097801481156541989912769827638400392028851562265882885526587950445480172979050686410030638356967139693904485818611912755878556018118324535357174218821433752963223760931047880352248030891844054410414528791565797566062514901195602941856880501659512776311400781666397000665639571950721016989722004863859982119392177277756024666737657624365992135014019907824350457704281834678014523823585382524765620556837426718876178249106110061818364336755291590055929297941133110831861228360275987938809624011485924185308208703943483726110684547288547178658696241652722431550134498939083599018051827311254644028248715249318163571442241165388368811914249315997834879098676842336191421350829492494469545696867207547332251514749332669534999460901381249633427670059153355820846697943825041952025141701393814937265992231476382329365788313434402107702883995204369093228839026126489622)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [367551906770712188408509281501363379918,665273642082166178446395106829463916428592858049691167566591822461578368295458576593526990897425770716949,27422946905149826026989546490666774,3453602213902608597550920131689182179426015021244498761130383192368195087822528279,19148456740462739592814643741040408,1426203646406363384273394835225,21905774902143333542426947486850842,32291636405231357677767748917239579,23853123972658047252902510973787932,36672844918835944825018471076175645,25963197755239945819331059543711521,24016086405474351366305971874012963,3169281252668745956693143199525,2931508511770089520916028694310,40242806535670677038394628600504103,25963197755239945819309065552830248,5159836853209985630387390553897,42090544034732784305106650596962344783781367223638403182173988652177152168802014745036764334897883045538752995114,42090544034732784305106650596962344783781367223638403182173988652177152168802014745036758289530915209444497399595,42090544034732784305106650596962344783781367223638403182173955726006006461107576847078617856637832081087221833516,42090544034732784305106650596962344783781367223638403182173988652177152152468461132831718088655937917610897809197,42090544034732784305106650596962344783781367223638403182173985661944980688299018322845663703121651574137346432814,25962752096817538851015081432751919,3723877189607836879129082044208,5268813058533514346204580945713,5199430377267353556949168987954,5239044458524485725745940963123,5437327665273008792122359422772,5278660957928441062175480717109,5120204632899912386988392816439,5159816296010221388152397012792,5318272621038750063339484913465,5278658539781617894542712938298,22068687852418981315028874801880891,4991680133381109799695511461692,4991680133381109777699910098749,2931508511032147689380639907646,24015571384941455814010702051974975,24015403025097441167866622859059008,24015571384942783979584009139953473,197398795728060430382278419822793563970,26611719832346299201820073306660675,11683341414609014684498372260437828,265863855375866753692341680591165988677,20445896999212123640973902074781510,15577564092362419610404890259660615,19472222495993072064118043697127240,19473292221276414624823875779174217,20445897030648032089936159517908810,30506011848043777959997407119581003,42090544034732784305106650596962344783781367223638403182173979672711092407739137680751662708544359864186488069964,1742442458415038590910637794005344580050765,364510647860683665497886227576925390041771369619029020081704010610497101003418434800675472273781533484453144926723919,14274088619335996136739946431877354068587585360,18423931273075751146755429730939428114502195467014733661011293012360696214949025452316027648253777,163706025371154781616953599482190788302644208738130,163706025333054456176746963439358066351512062795603,1484762177746926299468461386946955825161184173786308436,18724178131388589912032007033995315764958243057559675564138977305048365191771329039272541233356629,13731926382360396385415947527518626607452636124319827107670,48552154674371923910488,43829788191502278696793,55635704398676391731034,330041766593454182076882779,37159692092101738298115086899847004,26773830569670458164952863059582813,43162017529416284924488251405868894,42918628614172464879400884390436703,43893452080509369971880380652953440,44867176101329992963947234995576673,44217673442720059681730677354635106,4753995642296199598409037422435,91714892801540740355956259979051239862490114400100,1604372926958157698836743419768482128931013011853156197,4753999269073820613670762749799,42513188354921815660128986882416509,26611363294734209913816903898603421,44645758369276766894758860513998297943791739178086245849091351214294102092626587063747111761080375364699117690857,43833517618433315315690,625579151352556622603540030836528970464465735516402012542932836388160701352818703418204420005678082162453854758117375]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 38146613486532595041826287683408557718309019354427223175329250567365643887091753399396898666875978735136920085128196537211288182225804868953715457951279198291385916889272904934496950538328488255401607020019647761529335679038703514621029138006284734674102371551319464289952315764674444120439109148970975461926421825515920028532264276602388856597806634188821802803512495145416357865245486558490467777596009858214267245218025720106598476057085965149683256697632809736331203443307583696057218412951481233994446703904722358854414492138049259486753628536685509831812427147375661897731352500865575253527263313794041991942051389455020820666155751404916150196488580218006766178094379963289370214234099008036569282594193035261982329718917741772383000554439067858069500185320778589472286838277953430827245312067568355794662415034239994040815471528250907310529099383393056980278044915070416538458097318506924767993390882740479824548195159103023636542947883736133204883505687743829848267562365551128258733209937051593486298113624854481373024256104403493061671054422699077084098323659702304338337402259741638722377428911585396880322884740706000203183187923551175626708277352161528962505166106359910857695115095204942920137093765517593748522491429632160513546905734448308722405704538777376325771650977138108746749430170532615025541942193690570768714685510849570473777497413767647776741880798300269721250525338161733934124964188098607534767275867558628684474780870770850954574461718540364988110942825614720062851766877933624303286624498876196156829290575915581501135427146179513503312055923361426668000321319435004969939547186431833676244887735021579450648919185471434101002134084485386895354449843100455322613707149582714476047026344610073884344360029769131698973905700249565468693176558163135709062075413385270223506874150925325360732682550005906220734910779902579381101618083117045897478201882944506804947066732919073912304811183414787229594776928167476838563820235446937650511468865528026248215801891248543930975357314283592869308638022471915812611212616925362084163351002655228370800756142999716490949992374359352802161608213621903352069807233006838718918952710168235675174299738010144763081135500610558274193789617087291450752780155664036697396249529397753774502492395321387917664532768598996697623527228938518319114195436745964871577744302842319694567438700935519212591197820278593327486041399267573512030336354695026904362322464826668339194626232438401374553604519154855162838529719878330021709981715512699453219471445290128211997181576597686993528056283999508759896789918292346601163842437035411883478633678368185372889690322570350509909493706350553938966149802110918606732520319690702944892124569144499033298399031512966384520972779083727915433306253621226029647519638907284158618961348389195271337445068727001533368429592213203811699721179576247657019855905393415837375083954355645112440270739351306753336402286438456795045369231170259108706305296222952074145765766633089284806980975629513995155317808347461057049326874282584217867128347245202774282532511730075418115851548786635693599511331387653105022955686620)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [665273642082166178446395106822226910851260595835717981003548828220748994253856041341060891896931200115026,42269383506331905562609613042524499,212690516010896621932307325074059075924,43242939167307185580800907216593238,30181453671841022995932279750631767,108524213413721982187621044777635611778373124202847,32844913540793735034275343907637351125039303025813981802494121068358938814567648829793,3169280043742926342063968493923,6686856682335079507896354508159535910949128147187002248253572974682472,36348613582981044467807019990557033,388070205934956382462779756,26611551472500956498200064340238701,30506011840789337598651277476897135,42269383495449064068567368479187312,337644439134734347909319231982154948977,26611551490636024402067829469487474,43242770778445114142980012639428979,36348465030176330114072247071154548,25962752021863399894898354881601909,24015571384942783979584009139691894,30506011840787713942842038577439095,30506011848043777960028198278013304,180786690887057399443330880924664701305,43567457716127399983701145887613307,329669071219445976476470443409854177660,37159692092101738279995128829878654,36672844918835354475021980060262783,36672854840489556052283616873849216,44217198072534424908549013467734401,329668746621658110020739245842059764098,2765985240045063563446242651354296838136195,12533438077971378875272421178090791512704131463,10129093363857119491080892857455474781945442445845256060579629116442691530522316421817786797328442238541537672,4157602736834261982524775557536456938529379680949056731928552751720056629990039946,5397346620413720780531966004702836826182885774,12176773166748799625150492976980727700895408529,30506011848043778176238358954811795,180791964947377231140621025841147814292,24015403004543193477223899436589462,116933333969616434252208668891460359412122296525207,23728934877907250036687133182407866278515843481,960911027232220818239393647272359377425656651473592735,2341268975356205881830385299460412090524064,343610791872621556206735088097146544546,12176773166748799644962375064497673980281463205,353584464634741726735062828236680896937,329669071140206931710863664183571390890,25962742186043669650285107191521707,220665883638968401273975945710154195373,365493630800181551136541744254440640162663033972343234853548773874958482055598,1317147670172590514522578870100547730389442325921800623,2824648595312893698272736720407064809215893178745207184329681428796499812092219553305949066868408047436797377316170867120,26611551472501989533882590584611249,22149460978615287249293143823655346,14674832311350566073012578913120812144191971767,2824648595312893698272736720407064809215893178745207184329681428796499808803840896534671793190786557491874575627646509497,13993198309677896478891597656648092054842174953992025464790378309729023343212065047351272179271263168298315648028753995092231087466848698,960866084763298995719095220484887620528316991672525246,265863855375867962913309200400767263167,329668746621656901094343174866144338368,25962742118342052648240021454496194,116933333969617100732574493059120497116948065427907,99750921460081060517222040804500135876828135006671,36348613582981044431769426878964176,42090544034732784305106650597326617452152406381850274238236414422996562034981789536447817853679868868039207395793,138253991913213185178547718289151762900,11062487347334487942603347811156493484757688789,26611551472500808888218682208199127,42090544034732784305106650596962344783781367223638403182173988652177152168807996352187059833260136437296044024281,69180182182569207021749842775013521232620191949585935827564080962698560950012508786299342919478583770,1486468365370321746775119793369729260954075,38944762012252443229207136328720860,449623820717555523201883389817392524193283035694243110011362424915015889101278,4446972005443589870698123633121,1481023850745009956058883831352976476479970,20445897042735962354718315838480868,30506001937269170889530869017256421,25151990495518135063633940775215590,40288013329350044787175,81210161378823094959616764308066928341758253009616171973451233758260189219212383933626380070342992362,42090544034732784305106650596962344783781367223638404990298080444404135418480477053243769842929850946673602306540,3733735970368301969457898136046,190364379786527528689797573576860951731489330012655,38944762012252443265240331392655856,30506011848043777960028189687063025,1708164923426307445814865035019926654369919075949203750060043598924135792589090707108896436941402020312723083057853822174528912073206,42090544034732784305106650596962344783781367223638403182173979672711092407734485301597152126055046308286227915257,11330145295695090796410666288185233365271650810,23139743208599668749068595144130330911742843395275574925529649534770915304004776977481227229797619573044046086063878928703996,42090544034732784305106650596962344783781367223638403182173985659021798909668320393155211516536355143273161007613,42269215117471162128203851665416702,2923762594129417022282884521861938875048447]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 23049290448658920492969426853898878614296647094878592384847522652443156062233897658358152265475668079672866832501387867494378791672198442100820938254062364219039954792289079541731721535817756581971697259030850717053561193472168571679899212193237973265576001790268390059055402344568062767586367217754128087378231954811391039618989825221994908041888517577360603144658245992240645064173973679923209434562331945711159231208852074865926770682034558422513180517658169718501083457621598745149491685663809575881603514965445507487185455151718527637577085855688077683024740148748104450947010816082061883169179536217770053141835869522801547682825796983145167723248851753353106723075758393881516141948422902551273174132698719180682113377355863960922607275475825692480507721868353994271987665326385034861956795502958206279374806375798266798205576896905904056218174851825459404232524875985328742698550314872929634263229795793012053800334366462104444545910390072558263533350520221550591964996629713205513843517600146190204512705226977735415559030359513497504061889535602209568653722138920671381939587175788535365246400666241502230439533837131606374679702637800239784771170706409536058468190896470011390130126071891500233507791618079106563294567741562311494506166699077289863451892658542224973762893652379869346787786371172295659336338666333982591636952208113901864912487209727233395591429032964355565839712679931866871648148503857824486661194447012801497524344527941088976452500507741429709642576534302977276809203737811958948587709727149119070581957386858860759716501357621425368398974729457099450028906713030233403539130493059288772229969510569857694558198460929469579804296969584666378417233500956007084731830120649514036506416636122668034590417557331656387953086305527518238138173641043874128304941105696650861423389975004939171027605020950395916427650328082507430392008818444326397890822241779113653339417848870344906112167373246556889517021529181285577394644306229380338157067191640675620356585439321565323313870503293749470131915648070893495628424729325730563119251688639140047171325314580888657642046788656184739799215303127987652131748016289941279808043486879182324179810411243433861085085054410711076918835464559653092952358711803049558757492107291393071813390833652486461197346801553535828607190609864349488884427398151883042674114677739703113861800274377698577940981817008650731085034768089032400895193157303726948505955997159546910735011028254359271003912423257524946161274104883046960462465909711559273349685527894879037701308002722282306344898715608757061972180848095013792290243457456424496511892978701157469132768554501246440211817856712100790672225458417406297108869930640128716547541967395509283342425939143509512351711955409437789023701473729539559079727490255234294536146539290336852276702474220158882247510981223389146141511997449563807353987653359163516832261685145992210525899209518389713506082922636946297889824164748778310160538264542637036528100198860949162955791207402440359364992643070220909846002109778644108451812190069562066707082046632680702373136410850890737011384036624081918874556285399884245683824464998989067786081042562026070676)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [30506001937267399659799836700090887,159517177289720607206426715067056169480,20446451664059604868956127637316105,36348544258338844324355649970381322,37930559479656249565708,37970849813664483375029323817427470,4753999269073784573876480516623,38944762041267400769710189517480464,1862167349491557058520433016827489010098705,227315350279694818322863526147483542034,3248480404210434936088977515028,30506001937269170889504483959415319,180786690887019920234345788377034662425,269065531904048878456370877026261996984509048972279466874809808220658862280769107863577114,108163253709872121097180694791625973284947055878684,289791500822561956476607513468725764637,232140616978426982589833761,47371563053654512607781,117293223019939310667490138593108784160215018873382,212690516020836410021160769756261556782,6154885262410789754812506545413178521960051613177848865331,19554471368832030211571950102782518,37930559327922571190844,304683694895006758135669310,388071239078751689385288256,42090544034732784305106650596962344783781367223638403182173988655100333941988858850072716304413228788470513771077,22392701331378115650560748293333574,47375868976515513852488,167497332061711025497335213353482363466,6052878301862798823805998097900429300779654751712496789209168037061200,344805736732530969027433681690315528468736960296045798868369290542653281798551003947850407856303856628909899077755474,353584464723875827563219733036420637268,30587775367369972208587614129758807,12177252340817508617384373940791677836912239193,15577920661409089415911617509565019,363527735625236163932819771261972025930416925577283759501705976336369652957584037145370304807170959866834865317372744526073012828,1529978646076055321957495859084146369471077,25963197755236404044468907309572712,14318020388176185384215104365935133688061862506,11195665625187754118371030811754408379378934380,3248457433439234608620227502701,36348613582981044467807019185250927,34888131550802225155689387042218608,658839173112475542384220615154782689141361,1486422505706640579242003248976725815698034,1481069051069654847481852208435033685631603,12176626154795051332668706152730938012759859831,2285666275804271229496094608642006318964629279487175853307016577390648914298871455159276806776,18423919049865125227971539177838598476589657347079285010370618422778049645704608939999770029892217,4549891071638355204385110300131858758770991739,2060145019191591904061881328253,2060145019929749903983484871294,5278679097571677947133996212863,1617136797513395282441248437478981676147328,14318020414759203727827894992865140775942464129,181448059778641439907432735099429429890,4415972265571236923769334239126186433024467587,11196324490950294882225766679309226676273095301,25962742186043669632255315518956167,220665883629064880959728941110247465610,12533438077971378964404104006638171305441075852,26611719850481367213785215750382221,910066066968730706679114304947423165629213724210617452757539234446,93547390294870793949459634688750618806789507588757,36663613475681846271812945831373013539505639246025000904132392460279194263,980554908393378670689491460762,167499928180405556846685500115184263836,43243127347495326209808013375742624,13143681514011552953858130199951982725437948920181880726179,329669071140206931710287196826682008228,194748884720298308927348689736665649560902680289957,2232718758472109208752431287835169063625285499811598740480011120588026123611459723288257012395,25962742186043669560208717403038380,341258444614200913996833975057638725687079334980985517,26936109643867417779956117622104751,19554471407518985271453898510115505,140912772086567409851300294349163864755,11285505693007184423805394908505548809824838324,219335195448358231547054779306701071029,66690969631197032296141588486259545276733544048763995127128762,8032388858218151860399957738627773,173312846941670878442419630641970230384118980284309043023132319308841482985924809814927132779888776379947731686243327331465798339,11419293812695958807772810829384171085278651079,227315350190570389196951915093632983753,1069699889406013868998261842636,180781498580257865092398186884493484749,1486409877147907927196495103754901710283471,36348613582981044413735236354482898,4753995642296361760984998617811,336186547877069676699747641668409112948875767330631482410760231886259711393671581784782265915698631706819178874905304,212690516010925636151960039780141015769,449623820394029579369599750984576473666089862661282170141696111219588491158234,26611719828719521742976185782543067,2562385144524212933223432427688523102433016530894579106502100571315306929172801436816564120333116804943993157032429593309,48213658949334922403284808269940534622488623243998194091991778,42090544034732784305106650596962344783781367223638403182173988652177152168807996352187059832522140573558095586020,24015393153007870083274670648599270,20203657043462478056943389569622765,751369689429974868041538829730631135935138553143599861,353595012795028115630153512276848648951,26611551471291883068604057329115907,3288099321908715335158465962757,337644439194155469795017474182196634374,627197981398296122329036155297791135069450247639989900323360944673743827785079485075998477884176805765897,1742442458415266419026415990804232861688642,8478221253777267206094258496668103962163375410857364990885160149066009532037263368459719907844934,40242806535669791162333526314459975,25962742186043669524162322023097161,220665883638968400831200044745595855698,180786690857339587454879779502661608276,3307908780684068553995091125077,337644682622688420911063197948195545943,3248480403915251002112605725528,200391847885492314561897587785178607931065869622125775427308217193118193873324635229622573362149960628218129351318681155618841433,3248459852176353591022632313691,2341268976410901087159471533793017685517152,159524316787079927810149451053065347941,42090544034732784305106650596962344783781367223638403182173988652177152217808657188802198571986079907470666474343,159516446855584661340452117844467032936,159525615574431453457948257700445430633,4753999269073784576075235337066,159524560086853816657220478641268597612,13448069278641023065798158479099237286615566193023550240360978671770596106183594446559255713848926244725014627239009717677135854938727284,568963797815954788285184355259878010648747671164875949566593270065442698159094215151573681704201391023075,504002176448255022274592053067915487281840396005918091920156555231557668308711853833825104543782496674788,568963797815954788285184355259878010648747668553503538951286729565231386895972934671005678926063030346725,42090544034732784305106650596962344783781367223638403182173985661944980688299018322845663703121651589533193577446,568963797815954788285184459019541844047009027194842805509106867800840941295346923546038829175849183454203,165508358816966952333725172949541463039]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 12638142268021558852511967044686462539245782110960236533884072834313561400256874247927198050318638400017801590422519382012846800663738534873019735089362161894873023494277720042303675397731327947975738295754061463257344505077393430801729846230876942299899799369013354471901130049509443321227818761070889720252869130683926106441810787527003256989987081360629695600099748381594636947844281163536481978011901069904316627787200764660600043028872992284902020442379358556848570626767618039361451608370716227562470755752174274499308458081275764052483954198682671306579508096884091064479972705695676252283740931628144434749865759919118574847571963124076632144968207688564558976460253177444215957564751947068424408600847396593831247134257162541294475659687213862709034547006724508507004794794389186911074054323313106538276457855124682982364839746383595724758182818581180243475285251550110858529097334115012796132548405794003486311777177762747445608684040197224437423452663816707481554569652747643592392793375163393514174133631194014721718259064603210549574214044707288435479938430965351400312851128543207700798880878433413709318715247648626716414057273475755985177845004954872238178047550225297287829818893048084873030529988416780365981051457334175086610700761093075150085784136947001742316758274027392693540591559669246265738884502096527336677193000763971039463458611489577393157398087830637204906243336508006600710173593812231519510407066500952209196549484070751917857927142880676020490008361352855061809953051299792355340994545370572851822193685648802659333172733628672200761162124320759607674182620363066411872960297970917250265285675885803904450482859090487104837198934795270339979792338162186365474282665157981398680052998829674674709482494641379330944915197691875548105601213671455578843398084617060514125314094934883902296327072536617067817487616578348903705159875044753404769409981726079974759023342162850376435744028429583349314884904844187133737393505603779131585671517389518469986219200334578274193448795896326876751484579895397905624006753832161594606010180825229160387727486239696189231542281763349545987777369442522958679838216458682766860768392002361217796888816877060888776147942145503157855870728635894779927760390356759902153163263303548868404373175320780997537283989058529901831705774950716202228771764264566777120126286128153686862811698785950623179496365903714295454099756551097431044742823127813772970871455317324926479584439640683741412918540946028631649637657713798490781372966471030008535374985415834580481447680823081960525496820598411283229058725124996982311156845570282756768524957946127359100267948014030419303667329690607920523865338670374520080422822381158446143425508036401833065011524406216755600947421919275058275261144157141550859424550949474539471944473917026647261576285417695688538184977298173729995177460019030760794445802472401458577775021529400560654804088882487697558816948243424180006600088957355603253015895930153299421900522423925226264987878614778424810253507533124187836843987637948507604073121723602916828086001318867303170762095341139596610898634934850987653046964359395823325763053319014912449445962243920989408921086204518176605713707216173957271003270469379364492625942549650564663719891411859262400554418676247766711396892549582031946293969496440712671724536988554779555544538102679237800387131757694952155533643799396462207918409782072248133215438282821408)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [8478221260242591014904267416108573200710849093464155883612871734705272586806731064333696378185056,25513157709174282682218376104739414928141933905928956340708710,24015571418791378817272311907100007,36348613544294680118145767288317288,42090544034732784305106650597326617452152406381850274238236414422996562034979795694454140479870513157448786879849,14274088619337862504674074154776337211437393264,30506001937267399875972618813482354,111909871310617646245355233853575231325261349740185195274498075193665791230036345777071494,4991683760158820860556136326536,8478221260242591014894315539345622941589112394690701181907181068710589883902914507910039767983550,4437086614293820216304707610049,1017796326450663813898155357799849828476367701811504580,26936753373896624423361110571656646,26936753373896624423361113792882120,167499604147192101635728553459038299594,344805736732530969027433681693299650168032513080117446559632706950194680837317136687706527621485529494208732075238860,11240887865733440586796803203930203097172059600,30506001937267399713873821238076881,2700641055006952283004910642276899954894290,4696078086987366182001099275783981728509271306019914815339364374489715224076731577745498255047139831755056189220411236959741667662018912843166865914302329628130,22068687848796336359231651895092707,1372175370584955330545332924725007549474278,22123651523946181098136961205594895231470708200,167494411364960720381014771497918309866,167497494776553424652923342283722237420,116933333969616434252208659219611008559932743362029,8292217847293828354302126349904862793132107195348826895281544783271185222968420043009961784238119221159923391072357167151895578460980934773663966707,11080950217653259260705327232912512349653711055417501647887920280797569812907554826698435304990199,1850904818551781247156804022807096573243060647674816825749124830067020671919541611213855401714732059384744848986971680338514401791755920067168310636461726437779532416055890071831815679]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 39500450691318884058315322853599989900880950535642031166375829667397392489536369400411825058104745621059247419181201747604204864594688818734159941766127221273167158179317809837620175675687079880637203745802846433628259838487462531851676224788209469457997957197462614719395113183353457096122925494154354841632424665233128430307927703256800753022668075513444294399315724503138517524576720264534676697714846112866865309952978776787533877668058441889883869843393883870131912517480370307926360257030909048667303897741788916082289091042028122957120991771544570390543029894932737533208215889320556787457358209729985548230010384322253234191034357248784759817427943731998585192036918569512172212922988423823073666078476929387717885798218722768095396016287712180696302408020416783324868410702013227384337036634144698257642182941693683134203055416155339982756198790422772508874486566187636167043059288090732958333371084346820476524236204475378887930399881150791658664106409076495041960947849762538431418153857262755079138603465944850065313069374533152970465419162186143175985673723638564628118194691108382339491544023878204728332294182481388076921081036094620576554236149408202053581411189061251232167200205077230597237335661398957859209389924512498875230187378446777761004993210238062121218958804549762849385184270790979277302558496704080324648684286190590528359195603333261000760877727026127743738928963493838873393444478473775150618375800571091392720828952689984159345281992259172599921498641941450400181475709382021070866322767315113138129651206154275816211599108281782544411674789280943419404748076438282464716470064388519869360805293077988976016123952778646977354724922306679194980437570085383401332114108398567128779108413670651459147180077167521439829703156000162652623605467091819051354456967635725643610164734621157897665588216159806222286651852972540568618409580939604633561465932907775455461663970905450267058840684321040069667201411010981510736920629497891747809475302705232983705938157233936724192877771351189594811583534802038889760325946370808668152009249868357634137897210078391326522376431845505793447359982104862398958633572527501572713184228173809913059117201697641454405634212272359641157493636311310428733395810172314143071795833758950510958982270586325643230314195576741208520686052962231860586808628574499629910630402189324072290985749953543108393648071702853872337972566661589924746575379640204129408210102733424815040457146435158177048097028560181380148605488425343038962574178631496007415121210914388075397730869260538999100392360096622696028743992423075275519536420963563613667618329837745419158736458960747524534683248908463774216478470978975551300122928021906639474211783954746682741513576761311095398481931596494793816297966233046017171415651240183720010867467456752534643037751097554708537855891522476639349444375996733738225549)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [14274088619337862504664399796668290998189958735,153394307911157835329419113029911698339246081828559666573986549228618165237146882996373704805685143124,69453621983519533337592964218439307181756118947696690565533651802898715442942238100959223131110745772,37159692092102181001852897859118769,13070103765463135331502226614322835946057890073998031693491,43162166088271974506668072732370612,1484751216796856746489698829498650162331813920358540984,26611719851690145459447255248676537,36186334530543126292360011998668474,26611551472500956498200073198610108,26611551471292030678585439728969410,10544766659305177203909880124860000036937766334167423395531,2700651024622608455476213934232889858729677,127330048706025922840758007669569966195510588873849517003977292738533228135493470286620413,568964071288992017101743754798627961343404686371967229570342018424442113362743083052334448846289426818828,568964071289016462530534599806743380923687055930657538068446862808617756416049057279004777289006245324728,171958839053607333563859072465860485567344115966989051691318473878830102749774477193573077586045220532097920861495830137064761343]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 417762572425001375737554230209137344308114946107679410251873673148911905726020175788708770422064067241021614928113249335585670634311444290657298177386016717779872354438480356009679055716195409716713181720713534582660791582304093815743053004406655204057282036903926102122063191450513711644353431921627076261606859006607710177115558202329773829924595315012119851629216974308565195544438883374442495340820853256257944911124809607622088456317249650947218647964079567378937074757237223536802179290453973536224405653952619042410177775447946289549906168800969373034975386766210244858742953601505988710312469185056585288350436048190424828511783270864773833858943297361811258548875426636541344057269539565394905413105663386531818435811942949064558487260151418884490122942670115599903709882430193808886596416418124121352145216256830625242601724053823396734119555198865914271500920412619550258977350319862767018939556187728848879276081271301067076685819757803931318436044946128058846525017893631266816064245431713744655465944836655636026174000694778893648009149076468262374548495269302398814197106099870720583340729900958868858649630311324132850871913683498432188266768149810398582937465345118287571794276991611977245158553742853966801437561084514808823657189127979454758650801990146387891850106711877953277867209840532529915591605190802656376441234747704026429246912535196045362511915173156610057406125451257390410675312065602653795513265593732408038241344360235332190684925344802284409913988144000618117665507845300892981860467296984688702724970792511242650766701253051175426042550271577007584575659098426115744483962143402079179146659151616858450249900940061705488897704300997609247804121326870043488911024264774097986737954605239218657300410323280434456094867731667236676548168761203795851603925206858239440578898613654079754569425014220696138423425409218185927782292015659378310798951771358724028829229860979849704690645876075985064816094659709084279519047534245790343305817665850682431977132188875447965035088504588907677687972630631966628271344798200170811966879614379685124097709959979649258104433800122283142800769636400130675836337994253362552713083979976045234509468069246886943763518847667155636499934495631572522045619835486258006440701193352442677997658879151896793238608243822959381436060663078418096610860605891275647089028617685855042740215137955894978856660077071662340193167988031870725786679678286931430820275399067468678619750673851660160675408840367777220047676151681649291784904395462768529829535050278118195747867086247006687577434893650609007501843487003847685481560627827973943422239963146260541856959753101881701387620838673404762971976751223908508404378932213120751436138794420684452629451694620223927463886955855716675295695825642200901746695100011399863643670216)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [26611521761939866039092088924285029,22068856289640299525054743957776565,1687921514361104449525185423574098441316535,1034939616672985752487077775872339415278376921231995382391417798443096488265752829465985132741,5268819102129108300886286182598,180786690857339584946068480707029903559,1383005125890874026729080467310815207747940216016906442,25151990551133740730670292272982219,206045106109543777319896053578794772684,2700651024622568861949056900735418999679181,285804384990262908855224656473099806928,36348613544294680118145767019423953,26611551472499923282298785941792979,150928844874945130524046899275742754051511722156011359048143674411441405273972009270288801982561167577,993848155982842753663655574120842122105737084078762207,75760039471628701704136921485489838148373866903972758052906716505795914782974556592732752267749872444355628869856,3453602213902608602487032069141735558322037078393464985427960238520488979659532516,180786690857339584503274565343962736869,218001829652820687655492902081750345966,9913349777688366083937593299324576213593536744337911617809369023648626337178151981038478261594423,2177973983284185192088931761632634967271736,12132972043740226352335666283631421527484016955,80118145535006691931093120420175289931048419055561920336790535851799731361284586019668082096838954386148781304132,30506001937267399659755852475967813,43242859934308968200162970861480263,329668746621658106478640128922217883977,3248500954916242623680628402507,334986226611317596708823565793022978380,319038817026591203874806972267650296141,30506011840787566422932642013620559,9913349777688366083927641422561625957083172456179763456603877040926319008137682104656994626546006,9913349777688366083952067310479240738021483117463997606291027771731831407683084179039467402799453,38182514110632894630530547757114332220269335817978211453769453870468370713453827889323258249741974273528963377510,9913349777688366083927641422561625954471800045564457317587872657366709059691455606341726967540080,9913349777688366083927641422561625954471824574472942696182987440214626564198288540282091456276862,135892864626922304167725628501104788948520122694286387069867102588947993421542900574975914325208836584,665273642015318793908512674067454687986244430383889025258732993799315395287075566569682840712032641198590,127969721061820175047273399423821528981203319759827200210713157667673707695284051341619738527646657023]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 52488137849727943386161657335359272363065401858604261903771207398973744811790748042117585274120854162397459187905663890777607721502688805240326508319350416315851396989806789903299761572188474048261231015212360475341621782566193150751652697140528717858499890969817073949506502892243889955040238238722720144484091262670874079462616421040099272198121054668582749525525920451687853710940912828434915669911555289906994658818465411474984609635247840811247929156194093816999315356415805604526141925364546196750709883944918833173352462479422252004208803033100069393004452873623469160885497405921929444518802229118619654636955346938679231829171940918516579560582444308276917518494581556966152430431424350979877252702604241282988304169229200125995503458383669850662238109061809438474728680093782128091724006388746876023543041026810627785706621213375933059778121519473549570482182929661689183397814600998326092931771674227610373987743729566014576713885197752185241029288014050257367225398881310769809925770742990188957004504964183009766344179831639019606263095274085253844247621540830219472351603425368894735879481275339905888300985398980389162405172519528940362045027281983529765479519790162918249410850562314514028591050822216210961409250579921683162740032136598526322371998061748388954511468055626254577764675750077877607657399469311314719245705547728723808086079706912489173897897671701621193336202044552127195748284801217694019153961396521499072481786797643173079409750119594156120422674938232953012981698717755574185483855537360491915891792793006340978468506312980640010555682313887222230152514919938238850311796187567260850162443048121590505737065722438117979792589202580610804709918822353810919773314854388397487211001855232324991428574422377559751771346773119751384826219397703560531860838589641537814909640372511446112993522128602101960870210467294686615423561578964915995416408805000758756295972872585459231269762726794249353511063713622262923444962592462399119185634696372096274025989314858462245568009651217756635631752611734452741657316198999711695779744373089941102718008575171605071528378733890519321926510617128243870790743462670575925403264866966918002733859032991872071126247584281472226455588077030936450652623137398192891787756450384618148688922335909988002338318754582560577131892738822056947052696801764140636993523075143124036584589414401668448288421524758054795676885936626886621821705538226978786403673608170517025934604305200020445728324391326460412978495058077930206325549149289621628427811319031094691092163873624230851518309349974433080511386023998364511545881133523297295526050277127853583923778796824528622591678838618181459099980264491611787494058083284022226161350342835443117017261255941995353732457708258533381413156923314701783317724945982373565894594324751170778610626653227231980865157679354229690975094592328965406205914821835185054772466452491212728545034304048702185805728632558033705133476415821)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [70273907754914997984717948100211850317419425637378014132212290950371885835843651424116707041619323584,1256606170408164245802237115032581054088056311486677423182503277738250926903200181627006412950731231865540,42090544034732784305106650596962344783781367223638403182174015590575331452004603075355594916059533507593129536199,4660951425692861327158302497425253209135947201311099221967010298123337999169802116262744353579703234778475208,568963797081648111225378722830231104630852929847546291744019811782634032939513299709680726449641457035977,568963797081648111225378722830231104630852929847546276770204608059348459430801413132135561916035788548810,4660951425692861327158302497425253209135947201312907223441204708220868863955840991425575447952782599074720459,568963797081648111225378722830231104630852929847546291744019811782640015033411709089815848810420675652300,69453588510943372952316738626737195389508414288057494512591226294891241811352730234407957471334345421,568963797081648111225378722830231104630852929847546291744019811782633368325515407250120925038827588922062,4660951425692861327158302497425253209135947201312907223441204708220868859303299567734642102881262812467931855,568963797081648111225378722830231104630852929847546276770204608004903280723451258976372149116680557144785,4660951425692861327158302497425253209135947201311099099301516148776140453097159038468245236281496930648959698,568963797081648111225378722830231104630852929847546291744019811782632039097519622334248021231769992932051,568963797081648111225378722830231104630852929847546291744019811782634032939513299709680726449643872955092,568963797081648111225378722830231104630852929847546291744019811782633368325515407251449126640934379956949,4660951425692861327158302497425253209135947201311099221967010298123337997840492951208406031911816507420682966,394058244478024068042782481815495045725086634384127607204309287790819444501350948603041741897173001619588367863884503,568963797081648111225378722830231104630852929847546291744019811782640014465494331830813645691629212904152,568963797081648111225378722830231104630852929847766995047147325807757028286576275576835738168022435736281,568963797081648111225378722830231104630852929847766995047147325807757028286576275576835738152629004511962,2743953286622677804845989246281970688932328755674828805303031579973604731966369609621328704746148045876519127038174538459,4660951425692861327158302497425253209135947201311099221967010298123337999169802116262743025378101129866488540,5871925420731664717834926870696172799543837225200647223059971448642305202800986602991076981405995889254836957,3228125138763973165406474091032535414579917122282472214188227484048793949420176770781296663687353604661423780500454091486,23139521292803225176250259213574674917096596920280737254028750264700926433721064624422921030498929773842621686001160165632735,4660951425692861327158302497425253209135947201311099197447081644269116265436249681857797415679877279840840416,4660951425692861327158302497425253209135947201312907223432225242161107798420239545490740414435727139951192801,48102813046633797368503720924743047573863114548843702051307286107277764221345682251702908676602290406090692733666,5871925420731664717834926870696172799543837225200647223059971448642305202800986602991077276589945259057851107,69453588510943372952316738626737195389508414288030551363550367194744684989111500626481391835453434598,18424713496382754767329775599817236438150084983743707966025930284102505679722524840339974407891690,8478221253777267287625459699209437149852637811152203992202567367006486228484683823946600382835435,568963797081648111225378722830231104630852929847546291744019811782632039259788807521545017504509815007980,42090544034732784305106650596962344783781367223638403182173979672711092407740466908747447623679267807508551543537,4660951425692861327158302497425253209135947201311099221978990957973856599551466462867035574889495081242438386,44045416305794837118104580830111059051669895019026130813973186382472016744254461264875273096980574753404117112211818978323188,8478221253777267495146594629212056135533762506410063847984868009959184592950072663128412409408245,8478221260740521350193210043284419843776531110587161968729298779114530093138369117950215257697014,194748527886597060954438363504550474099199276329766,38944762031595994302880543442184999,74556796699004270321168920005789641483466885201578479114493216995650467293055416011086498767855048170897963854632,568963797081648111225378722830231104630852929847546291744019811782640015033411709089815848825816522795818,225985959668106341627312955155345451820,70273907754918976570609226393349093375404600204098817781418669732111409547658796700092807308623588141,1034939117771264141671976076501906879223381031996277342165467469135798432470239827358964296494,36348613582981044359694239849687857,206045106109543777319896060175864539968,1595382863628683746732840535666752228087485845148379969,38944762046103104066183100967594825,329668746621658108987397322946716904266,8478221253777267206093351883146651688933639114110534192226956298900219387060651677173287087090609,980516218044207988565208050610,1408686130622429187626863889636879279150692980798190728752107290400828993764657927723975982857903954255908261471138131508486901705654,2967419103708201272164256520233660759255997,406201786768264807550955544398579362193460586574382209040779050225860955384766,8578357880237797282440704732968606141966846417865003636592468018759739008565251637274126957259711,9321347339181299687691192171235089230290056540515761963215850043926768965761768877760126140278101087742962624,9321347339181032652644059108332162315711522915436828428214439496608700695796514790151822043300143038195674049,1005714842826402074404576184702972856067067804867111370698662182761602469188095369530030757579679170931654,609280023460873688644576617053243581019723319619447466988899758688151981099695616237748792928645339524039,25962128096456822784548699386719178,9321347339181299708061551934579945569846027591945659840488932078714730953764397369719406346599592840470309835,9321347339181199526631240429395295958226376229160239049302468479593306413329120920575272228960581380623936460,83124280040961026385366967009768372191938560419312907996623763441181056155992471596061229657005893850550845418448,1344019204339690086567020227891226541021859169038773205,67492380610020580171954666486547791554434828071790884591905661969933598400136677872702893443233502484831425113053,303958660165636374070560322160100421737272349355902811174876851485358871139672722226532128226777858115679426125405091750985444333,457051631168832901773184584093163271910575973194955806104705893424737724390043700278595400165812697696169459308005430339200513790695165448761333740513590592828759714815]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 527526909179250172003284527361181401848617682464115620939287138664167441026712196610290064546932167471206328111361504181287691180239865470638825059846990404316636812786085698885305987593246298808096491158848997667127852689906402604259835662273872441549224659114197614968929024612213721117843880850351476023437874381961517599983569258278791005918537452395747458438961191013024776740846482348576715123487798583812727069979798487360047003128865808252088035541211943160186558712096882739405775737349989701247878884470565034257659694255651407960199884022608206831873135948148685718348809938449041531022199840156847261595811810766987036458087200912804528321937502088915785046095242936108119945798673251380210795658171759540179059995732418051105688286101234257784111520691238680225845964055376519885351323915632063240857370395952399413907975597712434762727807075857026094840689688708033940072235682100114147452616050990685438637499113008138502196998316551347937049786816978580890536339996369886046173561902692928000299642597784142420121610147807190864955930683607115301426894716531606530503098942100325997633414016931438877306299068366288604630260785189564935864508095402887788646400545014010253427601232783471733381438724034119794739366858633065756736378608741778231417036627694464496291429606629695855354433874487465111275316881238057864090576173709735448333458773760323506615908838562708904449219281574772735569505333607441900049332476227966845240995449733737341623316248360552513694030317180343951691486391669139910521887211680800945566428107736986781347896412196312424240695106651075898412124276465500437352917872165989012493233708909729282957932547158606995401827389765308045609013975758158814264227972796093052570775422385442944874626286633214841171738472312906665203058654148706441746328425169121441799866952771941800993177639445553165703092955979205558430846750330302035444395265516510224990160350875882348716548942252841495703342653515989509951022457722293017308667720042054642990336789162005789368369237531623220154108122599046399406738288653764238386244394899122496527079955372549142659003674715627205481946490941323989893303997977670366165492988039540806102150898052825272970576733713764749922188486727514851632959945395309116515845009393338309377783156299414091439923961859535930197398426142774307690881466244525342243213279417718433147385554902223199982624417902715412991096890567468664551589104754721356221208453094209541371854098879917471944594735995904994826821243292295774502684471595031041883780397541125425257970114421636050044845731609991165443832126550480112923963629837334672733730530858695767681404436812387524075135895584550996920255493962721355418230201403020621182713962545697378557025498863751306029035021410574592705141631940648650253454547278178170223362937977556216953984080675599536020052496603560930468395101317391604804083357800247866627737426630571683613275344826119468577855884691078096638955053273611526695231530152593373866429874086906810080818958547233286845614863844864)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [609280023460873688644576617053243581019723319619447466988899758688151979558222578002138081733297785908374,14986318988000831086490515566330395714770879987128349004684070272394996119656630140152435408219448,552897581957239312368150143629634617187687662387947537186687108511252427320286581126026623309113616570238944663416123,3327605041181273868353302928756988505310051485513256927745533016107454859966721342,4529336991393704446919886243636791203154592341167370114244542975947221243140990790587948414607680523010413156429436398916,8238815992433885797596360057985475409980927037416692304728412281641932596855794685675143617104319200240971139,8238815992433885797598349472436848645191874336960951281045418084626860776707488573003295288291964442632105366,8238815992434119453773973589801707554270428410769830170356246054480148439996472245909689661059535569795788272,298432456747041869422043948240430968307,1005714842826345033913243952604997790505593537349673504963356512269161681581413059079496099621291700628982,506643178420609789378596670627011254870746479997748722627869940781504414625271,8478221253777267206093351883146630296570851353519354414495894432303194947018046525228025563426296,13911880449061138536361561671982655531363532524079110806017189269850514559383883579737855805210345919097588167798163691213332613004684003442801356287]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 374571671454737575983978669592383719486901132152752296559691783144523441519522588208985455699430259744724621847586061017278296107195243957138950906596517907791025514832158291548489714757336208414292445283559001603885727368546750141281081253244708273644497459457309965507844948404267854592334644842718267832819020557492856750319854978221750366286840751795008198375178138258860184342024754248948031560187858416587878913113881440333763394099142913857511244341539273964695337845323888080668928997511350359081935987096878284459180729201019645501242687187924018352331648267175486638983985976964980676189247939924368261121189039557711844274407670544570447871401541748896311703800446854412618928453845219273767628060592964934626709432997852065278638448875784245427592263228412657404272811774250971304482325739400997042936092500885949387813970109215077651820790952683195384660769525711659826643936075873054275853390012404333924476703815725579365219186189678693253808939106807442912330856266696682466759937554312025898481383637644673575088912781799695488035911398860784225393392024222695242593866127275163186061865095889580520221007618682525845069459920979971846576726612126024247906588331821345450842267885475287724850962551223804581482461722316489089138307974005991004765951573163692103245596965482626329518291279752299476072415099482773772516738859230102632220320260523362913740646904060823357646098478832494695612317724650356537969174388665178935041143898709441937781054146922131474030720348683669006934996178615911665594878283550469429663375543726815333765051199478730349338851723852277999267171071415497438212143983865103720246462709847672539256486646480054130188437724024148240647576981241687317596873778446289340586185361090919254406549219481032474187913740013122799505879193242049136707479007280986962171531999811025438327248029352584074577606612227598592832867788773029234483486732263834270343831273032202882114061926036369691396128372121687207913169067746981302951739552633778191727704688770588392625223646169532844491853565062079790143432139326617509539387304313776337980185195046916946540898876324900323352004166615471883731295995909022740215829110083638741438931609516784201969301790292565757116653088782370724312248658697392773703405786205653887493924852524502679040829619946486878017010733093103923061788147748986666814860110929075761325949482105090266343114219648258386967577347045206620491167001775187733329284560274692001445373625707833940946711284501095569521818047961264006202835823183792636846615545631844582793634667092703312558743552064067435579870334139365564413921415856993686695494694371647885630142935708452353566972410927325243822010931194894999276841233946157208773352938930873996246753242922764419833827039971389038291581294465143293308441953416957933328979641058291989598538165991615850973803598052938037725668)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [568963797081648111225378722830231104630852929847546291744019811782634032939513299708057250830573314879149,69453588600582905108025832348902007609602496504442621972479966546089461906043588598548084515041029833,1595389806252153703421801825166832420255186735115382548,2052652364263082182445058595743188119564054,60127351070435823495403791928075784677732787554972493214100762717152270254343350129615693832778327792137386700568,40888090232352581692427236531406204237525593573970031817302563416532314388465951951013300690365246681543671394073,74375002863876182695871169073882273073696694289483333372668427574237302192165842041366713090164502298,4991221952191477257376371646900171415713573434322513649573066823307167283748285150270178306929351399139553051,40242806535669791468534312994352924,609280023460873688644576617053243581019723319619447466988899758688151981099695616237748792944038770749213,5159836853800137316764074815262,5278669425574825219746456317727,334955235183432349224363921665279625113809662557962500647342599508232719470323968083381034870148077864422895876419360,492563259969010266074347863476289587035510005816601897927777349361602976022113551516294445471970181524589152856813345,492563259969010266074347863476289586998453822279289800307414188224300766421902773015846428481362231028927890100170530,492563259969010266074347863476289587035510005816628864456462729286221811657077301376370102547336184631389709861498659,334955235183432349224363921665279625113809662557962500647342599508232719470323968083381034864102120528718848877244196,334955235183432349224363921665279625113809662557962500647342599499251790793877420023808158881644628027010772621176613,492563259969041623048118507342189741717112037545264367589875248055566280905151423104726328854484830381048251036053286,4991221952191477257376371646900171415713573434322513649573066823173341017870268524047853930021012740086279975,74375002863876182695871169074544881176075236970017025579749906218888686270353200454502362332189011752,3723877189607710745351482027817,334955235183432349224363921665279625113809662557962500647342599508232719470323968083381034864103153618448969770315563,4753995642296253656997729054508,5659071313056726954894351014887298145907452722657525128366813998765857664250665885369382798078206276058850653127988850477,334955235183432349224363921665279625113809662557962500647342722164746671382613477736978601653582525131411023833706286,41038396957650107019012163289600721795517061441727475880219754868928187425985300510837678944787430612880393875247,394058244478024068042782481815495045725087539341122096458523862798925042653830172214351483706336097638464070149582640,9101171472045985807900775440701676990012221919867775991016253487992942657273973379910400478971795061635919665,26611551471291587848570910898630450,3479275619725248328994404160306048305324994357,35535793400701528527597491209845281723974466543719691121104093929969642578068940170954439979789125585474393103461224028417846,41657524977319447509379147341180510025884494835511,5376637732640971327893625589613166388143297731814713234127586228329103606476330026519118394914824711992640999222897913656,4660951429520617020318488326625689550481393327388409041580823194981685834129373648971789538281098007594250042,195846304571209691234776208689040940844425784274748,337644682622688423273093164504631357245,492563259969010266074347863476289587035510005816601896282272792040396933867144368958943940489234315891009289508204351,1486422505706709907511571975740275187363650,42090544034732784305106650596962344783781367223638403182174015590575331435671049463150548670260310237433498283845,568963797081648111225378722830231104630852929847546291744019811782634033669689953797601145070227155955526,69453588600582905108025860392409047713667224671139509857879082167153090859422418089564311819082903367,2814864261346811340001456716493312160280392,343611360027686931152521571837562433353,40888090232352581692427236531406204237525593573970031817302563416166938979134555530627427774255270116743910109004,16588317414079640418697517580777022788156087109302204700380619442040148095365777316822808685490002,70273907754918977420541717077550247704732257418215703661653843692955818497664786396012446944778628947,8807603649199690506409906662756141735425049000550440135479642773814653674471179388496334484668022204649287508,153388467252341794489992241004556191790920072835760003892460731017687475238778708789012428047228874581,13070103765463135331502226938910752933639117512372444573627,10714344916158707364825774562375207997447814241448202106318013260300041456859195812600337750142924,8578357880238647214931388934122935469624060534750883871766428863168689014554947556913763112300493,1110982845708758872300775971889689737138785146049379564986641995449857259939329539758775376764432438898638,42269215117471162128214846781697999,43893620448823244052956347889725392,4660955911744164781905674104127440127874282940227249380585510875740346958140383907717859066375177119914373073,38483182627592176467113231648271915253451004588312784183642397910423465244671058170886742682968697533745806290898,38483182627592176467113231648271900426635496569776274022535471342472026982641673405820541267980001342158075441107,4660955911744632037233840598501474310158123183640068493374591392650855666476725209131710043847336001108291540,4035080688742879906446992798482553451516218352865848906369988535711217276693988567063141575485481558045847225568946401237,38483182632078227770523155771900625293935744442109604655921757566688482828517180491224713617648213175078320451542,38483182632078227770523155772264875711228068642907003763451167361683934110839456651459428444474257728554297044951,38483182627598191473486351597683223393499569947500537246502307927859115333136921569932503712965806718492044537816,38182550829014212899744405194848450053757775463889332434522295270483530519259020302365022481918189467764086910937,4660951431708335000429666502568251779640889790095961568545868726151391646915221165477683006327440079532961754,4697654129344748103895658160189440969716751912533270761406069220978532992788434132928871756028772598390304731,4660951431707867745101499886725536976387066186624484834052650275402665659176832223259323429756288016821891036,4697654129344748103895657978019761828907641929061628511919592904017275431836461636761960722910831785870995421,38483182627592176467113230653261125312198486590472744857415415276516789222344888309549379620698232185628871733214,4697654129344748103895657795894554087371265661779438387255155196637008158503660389091290933243710747090989023,74556796699004270321144473087335902813941254809453238628048239488536827286125120186362448521000320940446511640544,679722789401933321092136961555466013005787028260488623741576228447469401141259830004530700689714718905933438270943202,719027515827586094961891288801097350472437713026610531254260051776571935333820774967887958553843571208164,719027515827586094962559147952565932971357717696963193493117857239147478627609009209434924971369305321450,344805736732530969027433681690315528468736960296045798868369241478849269004209909568838245449807975474697266989740011,719027515827586094963530482391439804186062831541819029094509865576505524858929552196463039639642053914607,37159860451947081091712515110776816,142453181672747428841965300892918238048921730038273979276642850195683212144388312094772079934100844529,5013511306461440938228360745590964091168050675160362307036138262217283904864760130617539268821672114864022023892538535935]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 276008289768268812814202036237410901812460897851519271340456548958328394215088148740240954889770253466012820038212673166608180252617687845071010289748274524713383324202313968415157820397599929785879319141739793466068475705955649562796167019549289626557527136304136867720776288864044373925051525233718263005197476943546909354095470193248353673968944368777128271161642137441804129419268278624365893867088895397399220627076030159214491345950964010034551979995847091027159178779491997818334214192522243183841187315430853744449307149551992611120783014735404659196246030477424040131919547761222758725005889859467765443663149039555891924073749735302940904834484683574667178362864357474241961327276638391479151341066054530200697514933809137975335702563701321180456562860583073593170416467700397129070537760893983671322759546970986417614710014846453700036172391028354219694331564562454069396335820303884459412516621654270060524527570373783011612687730861120993700624147763585610711615165194666302497356812952656663942667731300396806350229269775614198273557348541859081371962828900184198972017413486918999331472001166554248479791770684921098962987171278990511539633448251758485524909884101525916833456118530043375685757276413088476208290072236181529734459694587718944404577389854185575471000584677638635034417918549497646696805133351633383949332019597892799711945447630226539067265434607167478671345617063212978446044784908804116843342344887212290904466443616628356342463806765026346767031705996658332150981900274786676489256457707619475034375670293118515786122668526751665752520528140734074159701105681007158560508026077375211858770208825573709980799527197351455763894663706407400099863258210854926404301330866444573134180914540335659372125599958141700384297323169082385369992497873540824961506677664467048989339142629792513513935736100873435929876620307299163512352214715240965036457795809565012578579617409842252983354836726427276235059037407438030248848436429490709773419362442560228250654415138926937040344405446574301623737005818993390919777335612500383352724521876702473720805262280421345137000020065343849191313669647733143925184579531780796881281616853951359887268590072593775021433266188855113991577612642492316662308897315624108590267926521847745908854580916188152614079590349661096282418291208728871267136812332984038373289550749113010483615276812568196028597896348598956231327340824024889589636348061028557067000702291143409678512450989796451439420754431633149349390559050436451499825614760521958926823857858373217879439895110284698037617258927724825568744097683089739687935351036147741420060228539662015249985943618326687556032906440545032572434217329292048973102588212307433112912944650169472788011548036973125486341990979979012954271715165084143343657884852355111987305636850801004403027456438565121968939741024458955456610816507163442402178809483282397621178996746790337897850056961099659720420658267790562762066896128600864251238618863359659683249020756886473882962779351168362114954764004776827868472314984220574585533013091352135855067027657156766938255182913610141960157834500520655913448742200176092909274373)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1307903432148279707620333808883692382500953886895532434672095499584537368753033973161311449176,568963797081648111225378722830231104630852929847546291744019811782640015195670985919029212201998417506393,5138005863614841834119464184199504978488936428666797263448973224142718769941100692663787709897931307817742451,9101171472046152681887956761913034458627602913989666969948028767406496701899779094308081566664520844533936244,43567457716127400073773138435027079,38182514128554680323519827988553443940544897286071888100404612699134443319239231870174235294042303181767242264791,78314464831436388012073999321841079094023894858000328867963211670919333720472352247768793771462380340619595854040,8807603649198956252712196337128461671617613329186340137733241833016243060353773599331350467773248736982053109,329669314608361218967845431165408784705,1340496007769631485000628939898242433077777381194187414682273746774207469549247360460245807577,42090544034732784305106650596962344783781367223638403182173979672711092407740467476664824884009762615792515527130,4660951425692861327158302497425253209135947201311099099301516149222220697928603738852251724176413226417893852,402582038136814802204471775,4660951425692861327158302497425253209135947201311099221967014317565165443422891283012705156139167572388065762,568963797081648111225378722830231104630852929847546291744020302437153984793041383707003171397417591484901,44045416305794837118104580830111059051669895019026131807932508338923842600199677784072236451543715933247284348577508380226023,8478221253777267257976352364148383843332218511729343165372318351098356061311449598695018864947688,8807603649198956252716673156993353387875404715328646113778805229034488494359687428474806124956844124560011753,69453588584277665357588833410553319451309156747952462634056385493104477928203882296295570155925254634,8032705809558558070325701127549419,568963797081648111225378722830231104630852929847766995047147816445934786058940905751281073411083236127216,568963797081648111225378722830231104630852929847546291744019945608894595747888697433766618560905917608437,101487097377535469060904079852962620948034621350115329857260942587918996845037910525805791019009510567493172003334655370520270663820409485788765470437887]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1043745218165639816262567428543593915907690767064491209115861190903689039756508976054519737206831492826742482943089084734518571071033561321330748561152938642639382163774043746993212811436649162604349411419996195042847484086401268909402833434835822995990240150148221311857495035081205920238909345954069262023730221566274940207067489247104933095148335759099423320027716439282660112842816171757228857226613467862190466085602177370411976946640878926423555174254256565993117186063236314968339971939444187197523759563822638084616708130691597191281713106246983794425412758647095704894727569031579027992255367038780246863806669622650830097008057327310704684263500998044283788214680550242589193460534458884066276706461862560809844987986246507634777749502090141860342280743635929325137223171050916093929168476463065203590089283086079392903066239065661111768033499582237007404774826522849834121003036197833021549328317286395687432943769077809515950866079035342166920729088320871159085729807549520771910925578287124533572642274947665506638508979210018174717723924526210885995788978617849342198046866560476476651156427905615816047820227653896210840344968413085184256805280432389729679783505135247091006469561028898295028528077598701750868451931561783869944886907436096062896426842492211458654253568317459516166230814569758061078434360567631568724435360140355072532428789485667615160465753554258006818844993035526927227173527291231349552392036259316835917273403416722042785567439475266635623140345128732877888884200434402283498192517992346188291046314391410398222520072010139890708366103110230391794013581348536918451152156308953825653762726880952614094335318974574613679080311122541908884403262149145718048614047494555013310822039792057015035378672441418747335671938744253794339754988010190325659171308480282636014286624332594823012685559147677739060159827467035275944498027555450873380416044151730967953194878669045382780504641244762702945641899125313499854064512800298549055073614771102288070910059382154168400817195164621116590652709482487309387206871877402425032817714196653800315603972160747673567874696619474029537885793163318196433058794700411536880175915179031886940430657494418675597201574711209889634630500922112302792368737136832252635351601059319244444814666009421384487920824222994458231305598425060868844700488854520159675760770190060668859180992170706836152614416502458842760893471878714769107841921122423314598759063235521554258234904825011064374679513736013766340942756195700013030276819989535157974954098647087535630963669775016995784459136588955546592994939484354448317482672807481942864055130633520824922724545693153331724115302230182280659517930862247932896525572077202222604843829486376229270106069525046085826699366385847704052787380575360676957198394390314167859025223241922352100180699068872012257324479773406824148004688196422113725134598774250269509061183617323102308011800)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [312791155392479034898135253736719256823365028111626519242390706391458900553628368706487213342253748005811130038596237,492563259969010266074314488678853444328621889415888429306618846262663511778027785081578325854049229520979140165087886,4660951431707867745101499886725534261074344042089129706969428504432479740472201831010692475543855500005323407,80118145535006691931093120420175289931048419055561918528666411137055401191292125579923789865245622926188950434448,568963797081648111225378722830231104630852929847546291744020168616346579350387797726125396551790057599652,8000695290424610526205691390980148832423167054857883032885159537246604917829933130735673223270896272248451749,4475538754757428636041913808066766589757007864848728377255014913127078,568963797081648116696602315880032619941003882799371800265254095220637720453957880526747332894996442493607,8578357880239132882154445366390665335100766414477544473476191898049001967657382282985064414425768,4660951425692861327158302497425253209135947201311099221967014317788189231622456221189692790693074105207468713,4660951425692861327158302497425253209135947201311099221967014317565165443424838404243013800132732277697393322,4660951425692861327158302497425253209135947201311099221967014317565165443424676144966184586769340699687105195,8478221253777267495152022383395055332194242396332346093665490040490386494389422237378783337362092,8478221253777267495118550238532740108276225899516091956713831987199185620930778006249178839233197,76360514105272211220663076940061283386328685043452534019721247227679749421408488528367577948429131830450890846894,8478221253777267257980875603062158055864972352287338833205243949092101200570425793170715552363183,8478221253777267257976351480509171880802848601723256673216903391967310468121645958043089336644272,568963797548903444863096689914214903781247295618484589345771005729346056795259294377724805053877636412081,38182514079275919992080814058907674290146636467629779040806090973676037702650576108363984822256656476946884047538,8478221261734560724128199588391720748490831723843242090324292856495462616046859981120925576835763,8478221257755974832849906451148662763316265003039592883945511116971750800901584005020658572571316,1034939118864082119644003352760225791751657094115242875280665477666166492671529745631307477685,4660951425692861327158302497425253209135947201311099221967014317565165443424838622121670230727307020850016950,4660951425692861327158302497425253209135947201311099099334443416271165280753276281072102265870886372183749303,4660951425692861327158302497425253209135947201311099221967014317431339192168167472377934811802864307065172664,75759250501384472633430338871557691872134705397587916189368760868057404191835612748454052654790427794448045945529,9321347339181299708061551934631824948952831080159303375014426163304396425253380343993616135547013231655629498,568963797081648111225378722830231104644337839895930573952288791145027245458337910258447989038391408833211,1137859782614892520340727591473490099039739946726661504444679192185094285913855129085383955458482872890044,4660951425692861327158302497425253209135947201311099221967014317788172895408197514428062338739548199663547069,9853439018090428861991311944940595728766674046396783253853451858614176572978699831301651078445257584432755390,9706655106667064285248219407641262164555693887090013261934246172893413508909036803585169891046209540493259455,9633263150955381996876673138991595382450203807436628265974643330033031976874205289726929297346685518523511488,9780047062378746573619765676290928946661183966743398257893849015753795040943868317443410484745733562463007425,9486479239532017420133580601692261818239223648129858274055437644312268912804542262010448109947637474584015554,9559871195243699708505126870341928600344713727783243270015040487172650444839373775868688703647161496553763523,568963797081648111225378722830231104630852929847546291744020257862887506638043937408821923538647495324356,38182514079275919992080814058907674289241679473140524424643823077012701658382064268126667130099037957701930955461,9321347339181466561678373492335276341360851036774715299506659157424421078387379988676202752821071631656006342,9247955383469784257010539413009712727476520951051314295300425741868028608217628077130752736653478403827151559,4697654129344748103895657795894551372058583957164083986131625426189452769245040452559293789889999885689795272,4697654129344748103895658160144968664382784754563191515541420421640735091521200687274120615934553361666388681,1191613656427102783389511610001039093156104912943121583119254904283774771379829887298965883293864986522314,38182514079275919992080814058907674289241679473140524424643823077012701658382064268126667130099037957701930955467,76360514105272211387537064121382383568011891227008047663557049158417204960491844390533037859507217950236295148236,568963797081648111225378722830231104630852929847766995047147325807757029016752929665051394770178349839053,76360514105272211220663076940061275975634973855216026911178206671653646812129469927371479423143755324010593891022,4660951431707867745101500008149753434206321355597962553563137966655702378954153297596124323814312282444378831,1193853401169280587600069052281607537434226558440356232653057741180883183708968300469166318938688984298192,4660951425692861327158302497425253209135947201311099221967014317520563953027614898683113150224043976675144401,9780047062378746573619765676290928946661183966743398257893849015753795040943868317443411517907525675708953298,9761699073450826001526879109128512251134811446830052008912936175892759153054403228684327488774096537692254931,4660951425692861327158302497425253209135947201312907223426230893017145586358349291355809993754749453570519764,568963797081648111225378722830231104630852929847766995047147325807757028286576275576097868405074053673685,568963797081648111225378722830231104630852929847546276773127879008300154363464515368261012925904297505494,4660951425692861327158302497425253209135947201311099221967013952189767002393549703837712014902132063720288983,5568289090780637766386785989062376583836166813935619966474721585385637867238211118426306265627886503527493146063726031576,9321347339181266333264115670359912670760354525357752906472372157886601049598051149120723815402874040794329817,76360514105272211220663076940061001766395955230515177277248284857676390290541636400799275759003774502824208085722,4660951425692861327158302497425253209135947201311099099301516149222182580986434341419493775424610635673088731,9101171472046152681887956761913024507082366432837228633222768020510821118075165429493752316482792839014626012,4660951425692861327158302497425253209135947201311099221967014317520563953025830036729633719593870849376105181,641552095899126890594910202444522119938243746676738694086354826179574860961944799816713843906570688893679567049437918,4660951425692861327158302497425253209135947201311099221967013952145154620300100485808425540523115938614194911,69453588510943372952316738626737195389508414288030551363550367194744684989111500626373305444396544736,44375944290189961417580538484127444571584097360508271423548092814498248652045178860603142055899654904800384367749598585926369,4660951425692861327158302497425253209135947201311099099304510766433847410622980815494525383228108887025627874,5406898473399802287928655892410076683545598971574430724141683431376620811222137345735924021739839275068157063443492483811,312791155649379996570671651912166859478242561014869465253670502071250397296063661284974998187622142444478034331415268,38182514079275919992080814058907674289241679473140524424619237297478726789838001048634890101620671426704303043301,655096535529137492824131122478946487183739907050961206191619340652607192582684385390355808339691561304661667717690086,4660951425692861327158302497425253209135947201312907223426230893017145584363858260571119330945472551108850407,9321351819491236688675296607299590706853736317167536406176526988547834280796574221023591805033337766203732712,4660951425692861327158302497425253209135947201312907223426230893017145581705239999816100288051509300132164329,568963797081648111225378722830231104630852929847546291744019811782640014465494331829485444074131675001578,38182514079275919992080814058907674290146636467629779040928756467824938858066100208821157486941230397790246515435,9321347339181466582048733255680132680916822088204613176779741192212383066390008480635482959142563384383353580,312791155337428336575126028770571667777467838243967176086682198646888052297681750440817054781919890165233675967509229,38182514079275919992080814058907674289241679473155335974405829045110945366462018938667451546101997275622282474222,4660951425692861327158302497425253209135947201312907223426230893017145580376012004031184415147702239851819759,568963797081648111225378722830231104630852929847546276773858897446799684578015802428276259920079266886384,568963797081648111225378722830231104630852929847766995047147325807757029422490254630429628183490578199281,38182514079275919992080814058907674289241679473140523821502552198626077987823458434882959866371259527967126172402,4660951425692861327158302497425253209135947201311099221967014317565176335119279254758920193972871581587845875,568963797081648111225378722830231104630852929847546282764554242670641937478658780946629993379915796427508,44045416305794837118104580830111059051669895019026130813973186384681728233529843152007491089814565783344481785212735542375157,38182514079275919992080814058907674289241679473155335974430348973399424178863026761550935284860826346663236973302,4660951425692861327158302497425253209135947201311099221967010298123386998501329566353189682227367996664427255,568963797081648111225378722830231104630852929847546291744019811782640014465494331829780628023501478015736,568963797081648111225378722830231104630852929847546291744020257830219069860852110084036320864638175654649,38182514079275919992080814058907674289241679473140524826353778296338571283607959173838536826078265865997843018490,4660951425692861327158302497425253209135947201312907223426233816332696022469790775369973031123689241594409723,4660951425692861327158302497425253209135947201311099221967013221438937445245702630249080618926902831243965180,568963797081648111225378722830231104630852929847546291744020257819327373472880363868998487145233397166845,4660951425692861327158302497425253209135947201311099221967014317431339190837154614639541279192343993158578942,171958756179495750442732408402939365130699826757591641693372471972757445527858467165714153626209692331621717798583719304666133247,656327848222774820299514842482075975115148648903163236587840115762830029596788122868244050424182113012681502959448833,76360514105272211220663076940061283390851813529285197903454488829581620821926847304369162481220443705759997473538,91052789640346648619211498555654135963122248412283487020637197386245704281364270377097375637533995779,5376637732640971327893625589613166388143297731814713355460511271841289379907187229487713065086722393276082190294347526916,98213256993959615033114370637136844970398373777972450923856768066952073710976959892222378925249649148910594825940727979965115555544998622476344603292421,42269304273333688019813505215673146,611519768203051492855134059333812025122598729159347380522209615789410071506077913559621464676074061411140,13384328711059844967829503571850098399822931593167472368973311636359733391571692874825791652869094,493794873331195913633094482836938146669560969055966558277500046186678733664166619052885288866181898843240767552599039]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 971770920678954059455335044888989317365573943914489639760873493326156693965690190359877335252473947952363265899249208077642708946448282705667123940553634746021317721667368836170345484291042133794199763718988716863739514764226168228793858852840047927593546544631602973264548944128547820472722344618826809615492253238620826219571920820156823355603804378930280808339029568553323743777442954138955653120480630798840337052763381672479297730128737237784300325698334117647773999197722268512409356566007587507050581632280822633736093368456042798543574901277671405523094733148620577586159843502259078407625061739330648955867397754618348698081734686070332970752068829580823414117205981166974574334328496062945762397155442780135262637499151640246147218193206084180401748510769383967497161966903693631831954754968591603998540007891965079464772958132455511051337014876155897578810243796654728386505223636302835408609955493609682179007461574995749142498262608873393755927184007225960275137633840788105035781836714847778643184825107778863445099205077909253898938977078506690022614335281239386148133591445459808697789114796542147511956319184429059067513285608627272283917186567085995283889665050169079939066616172428653154209803678521435315870098420661888461658036885368552360598683837892810215892562435489185973268103469237114277166821462230549150172598520226446188413304822319798603045692890283580197867107577827051895042707655658360590365296837682367938039180836340448903842729866285949383180014652391208108205542959143111958959661809229324993316169814391108084349320897594070167218654636426926701246596287889071773468705569663227716399114319054333932765076995385265580106989268761413633549013206653730914352638170636962610186815387826707183886701173664165544898881935799678568434212119977269018373770553420445444570963570410182625352841891887337443387337639248966394436719201017176753253065570050017701564347156394487582269451313407359880424839002224882576141036708863886475508590790769783190781097443262119061989588696442079406311439984374129306834689025260528799773284520976077139605151160987690094272118232417411833117861888889142773718094725628425760245200800938871080253243505526550710256653574693867281448175284466449207302154820187008306211147994010428547829491748493522305892088125590476171931667912773348164643671090614268632886597981571986487109288748200094262648899492589403191748928761314858465225519744800687820994449602552785124019272897023603674291185615525135930414766815359197536970100497872909081184483188395988213155073847586756397881595101595707231751010992693026262824298386899481732939278161882160252755877537668026245194146730198436568239906827089604117463100173444881251153599611550853295859776675592148067913561070261657485455023740034707273193931937669441319965161157025601000431691699772784299609784670979174657359648381454791465218922200120781053781033918177672857504755891689463248472605660468469056601682131850130308262781824945543016649544301723615591437212890146588279253956191016450564386303673788784669584972460470923954120232985235135064065608595355451383120453285487254349170713175414802055770097424127987287905420581982735769049081044497402869759067666603217688067210101246447118786551491604258334957552031465969828727456605191452798511932919489)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [9101171472046419716934094449686662743806043840164603306574981568194875323468852555685086822032499592698901611,9101175952356189843931017564650987060292025893966617646975329677231802073506571735073174200013491794861995124,4660951425692861327158302497425253209135947201311099221967010298123337999169802116262743025251978350067561620,568963797081648111225378722830231104630852929847546291744019811782634033101782484895354373199703583077525,50056800475501626614107768781271775980639682429535424183613110648879274738107080648408260728421730168844820001965,38182514079275919992080814058907674289241679473140524826353781292051463177864027086419432592067934296235615302996,568963797081648111225378722830231104630852929847546291744019811782640014465494331830223349881270507255127,1633829188361797481423285119029192888269188829882082234773877971481238376715167846150655030663,329669314529127008577261581697711355272,1529960702877365596240735352364027015705994,4660951431708335000429666502508965324442087959463787833622786050986712425581537406496018172271083221223060875,38182514079275919992080814058907674289241679473140524826353781289493924537297135654985074229025890121347422598541,5497683158753043012885459488020668133935958863323279304581625693625538601824579123707748677442135449531287467820780205463,75909905845191410057471195275491397451948103515594436090866451966125760979410630375085671227569983820240735286693,330047522103732358644610471,69453588510943372952316738626737195389508414288030551364442418786073736920596995059854260038558397866,611519768203051492855801918478041614300764116721144091965989185419617108266149780565983858967401430365640,611519768203051492855801918478041614300764116721144091969278143933875837369779782199098572056843016844799]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1382870495966529244994237598110366221852190932056484468827702987953329573799996878755164024430560552110688802941654754207328689896964286974319049728350560225724609166849421153428128762019237084382732637044540621789189213332315195111421390379682487510450034724064961841108420674641923476125374860176820248836796843694208412501373435457387362817215671229337808197249601316733505145639973977911674871199922456709639190109799517426492342163382461688920416841051559740637655459508576274689512685794242620245402895655398224986822502278388108270638320403031908857928240188942132312943006777545419045860608693657840710534009469561699863790739600770828735311156413922202998775215689605286230041145366138267271426577990596719393852326620885542567326051058457229602284995611384895208618570834154463712030719526425909078210320961016169012073257525173767227001307605625306233486216441137834407579584424770341398632264455095783723603448874401297763808166461415516472344535175518225341300350964334547349301207697991518574265539555247190121475719247624004913757879269069212555077441014540138329799393170793707962215038921668740800414321545766390721794487418360874818331951105584262431146213421158419224757044411795781300695219353379818455683772957801091029359019929167151324854024130748150958639988020376156505797706643904695751701815982622574875960401277954372863381461200261563995800929357824570441846816403952292388054064276459845719065756136237763972332970388212435308566616071230705720250852473100857783577253684553759812892662282068206074301417755414286307965997811126245120951413903327457866432139743365581247421937932279815494397410533189587649699987572183854111817560265786310429517969673732895835831744989871338490146259916404858144196290554418594859175844828484259141096847510327448279494910771685821568148377691578595568245202632027181098003972944927275959020799872402375677226119842743101446434798629924763439856353201686580791250674050776570248586530712443868103042796013553559555382719150806155342992179624797819283566895826209158967153767182995365856963158909299812992202704673821271969534402258654987498569688035203230782681026748398160166562029018914578320125151274449933131731737430597192378246206280454956803381853585926614237187095653995908525098736687156322391894032269942628600396338063704454895497334271000007661060488627549238343345151260952048407388684626304599320321810257997049104922210647784820576081762147071169546776043503399730937502791991564311355049052625767985886589397434365187559288136147347752529887463159105009574829308623695127079898439022408949985287408422001860127110168190884551454580863256688404510800577652276244335636991145352188764407987805930992318665906805230439883992905989505336066919235600657761017284564290340896161895404395796336516327421175129096182446179034823434442617930170608203831171114520593846237546644425396)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [568963797815901824353210435391300568911396958362370573376509528749750969281719159672299906916512679704251,30506001937267399713825440041580281,4660951425692861327158302497425253209135947201311099221967013221394335954848641383966009182381606108232005391,82973973315665688609880000189876207468452555108387782186490657670313882328144058295449690555305808761696888666014,38182514079275919992080814058907674289241679473140524826353778298165359105509399146171052772762168531057801017249,69453588510943372952316738626737195389508414288057494512591226294892215367013705514588306936174852004,1112347978420169043338563022796392079040012921103602554611026016446516763975753649367705302949,568963797081648111225378722830231104630852929847546276770204608059348459430801413130512212408754744965031,568963797081648123161682905686252000181677061995098063795310849346544483798155061570292660685486929590194,2384667895700191233506416719266306522092724949872435374791736491527353839091571235344861232253495861708158779476508419615398352238519,72151925796941501508868750534036265417418278674643888932957434090807533151626020342492050897728376691563679561664,568963797782527026917735424584106063866804120862794445918581111920972529286652022690093491046029277116372,4660951425692861424940506363381776385488325456747225298228267357841969424373313835521641306302258568182740969,2743953286623081496450624394737045281186947120297887435689504997076719982973728747205892050222422480456587148608565000191]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 729809130124590977688607646215426855678715794403089072039930275946206839822856381512135366529685587934083949620875806461618912426127681330806190508052703590420574455084027092101644755802973523667072546317058376961260529003249759742460109453495676374604211699255308923765950216933739100666799034031985906070853119125436286683263654934116648324245477727207860875196099152577619743671760091929840076872176705748310976119609963824444530544898204944715825701214442611709573557503655101783124565356059512743490703691531518621742507467752950708521694813371076372750336225585564066861490723024630539235839743636726367762529161750332901365489619275585235530077691132713623156236747147467400542160560785703755533475850933048200969544298704434759398714327650120351784354397879604557570049763623032469071849776855682059464718258782606216899348859303853701134606236173465457626446960478313428803084548046451299149962468030290702297771394700690417925955576871423592819129629220347250775114362650147917939555919382979174627539901566757401772995690393201077258459578033916726927199337950218649743052543527241480828195761178110296327633750729709254808158145406691288510623334262625232934830725395209171444753811380709590349725920255405209941952749308655414370740797463663596765829782224116450990256754220807552550849953103126640256593005894154982968911162952745190479709364502387003017665314952508732363423937407738859823733467395104303292554352832251403859053385114238150403977263222637268642524264729298953498164610635156849014613610473969543143046371201060059752661374045488849100668594581135295263188873470314733760110797527318248560450407915043688380100843802210553159229517489419340742811870128684356036616829246459185100114665912382453180580760167263987294942710016950096566041597189539109639777614597166396570501991840725264208012690841665130272220668644594552346203883673853983305671963241265789764937657528081739507395195681032366212744268238323935363212719588930423966080021700637232101835744350593049610718877666372880566040901106714287840923150840837254105613004098932246976986938859501019667091451624770099934527201069021409616396108188740046162172036986632343396972016318030320761115701013467768082747593743718894305734658033003578674383844845589939061539177645161342955711030404820973479766277505453538116448349477452829918892857387165227912185160189948192288633307444705162896197968724535468280047964441139462919717575475812042067027484044345368146106095919180177201517684534801215060621365346863016516032688828176651688468653674947812482420499627213645478737209597831139904328222120534542153082023105984672945120869971383718164602734120376739348545908257990741219808134944177811937485525341894701168036144875627235348207192673862473940442908628169449341858661117610848755206855572567395354311960131844746096218618839844967559714216519639533470)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [38182514079275919992080814058907770631878759006203969782105572144084412597677886359771703626294917566557958813794,38182514079275920859862224494414472013264935783814578423681808531453878398418873616117285908736014506302977980515,4660951425692861433088650268756776915314302919504523994113845927719211409373976944999474128248994519851317348,38182514079275920859862224494414434957081398471716958060520671229244278187640373168100295300785518845040221337701,38182514079275920859862224494414472013264935810781107109061733150289513362168733691774361274739121306859982665830,38182514079275919992080814058907770631878759006203969782105572144084412597677886359771697580337581862510959638631,4660951425692861327158302497425264969711762573999508030042184099619679270848167197228526483193099163747334248,8478221253777267206093351883146651688933639114110534192226956298900219387060651767265071380674666,315254232085235109619092227847397876053051570187167572083291116455367292674200454320710985266196427248519361528445035,4337685633254643532393706111807436151737846787172759184631026863675906260410431428015580219266541068486852019184075913324,38182514110632894630506090394569153615296664446284240521580502494758761436290462048000668423384870965401157220461,38182514079275919992080814058907770631878759006203969782228228658036324887187539957338487060742184554685916100719,2562385144524212933223432427688523102433016530894579066029266462097812462276420983861720548138375819649952412060243572848,568963797081648111225378722830232540248017892333924320073508667396839501725581687493558453379246143420529,8478221253777267206093352545754754067476319647802741273705600950284297574419064902914313405184114,69453588510943372952316738626737370635744371622793496102723226000592138691839094150114774161635260531,568963797081648111225378722830231104630852929847546276771300912736859715451164920573430256173075562346612,69453588510943372952316738626737370635744371622793496102723226000590597218800858539403563420650420341,38182514079275919992080814058907770631878759006203969782105572144084412597677886359771697581370671592631852710006,4660951425692861327158302497425264969711762573999508030042183734244269939451746811355610373216534363986049143,38182514079275920826487427058271765125148535070345957265178709591989634312652438899997667987784010896290286254201,8478221253777267383958144570682227614248947232888610121537906666793592009792954077343372395264242,568963797081648111225378722830231104630852929847546291744020302420817772481247877249079026006661181585652,54885720243195200953368630381819918138342994347291653906651576391225882869,9119519460974073233609488554896183068316420490050892794692283467793450628835846713078611097267701006479767808,38182514079275919992080814058907674289241679473140523821747775431870152172138849920862229464791410262957176764707,135891429498398393068929319986891128652437417284914776060526808357643832415716641821365476902609991986,1113222590450879636022368854256989109348379273510119613260056308347459165056085324511026052458738916374836,1113222590450969266600216848432206950980146100637432327183802442361863992071393781040592800414808989088230,612000591251878070201290183573662881543594116191210364100596991635090158979883686528384435899987995518924964405295615]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 114120322033954047396617632249539361410224162171904644786152771886829055617624255367227872306829840179446631343616347699321807116727407184424446592802205123623601023734981990607315972632753785088784274229244916677330582304499007627940093498568264411696889468927719968426184007227752482309256663973871203645085809917845498006302385026658113294344937563143216720107683294745878790091115360165746626996617594514778778627566284239171589649920916000153521566896025129306983416362885080093527746016364486048835631911684573485865876565376244700410825874846527111001590829535898852613382233397079161275606385604937715015474762133699811265870210026476039687128423063008716437506791943798050043215145921065275106521500930946295608605586868032021759048683848179486414590300818059878378584637360677649496573265853784085125190132426096629149639005584087007355131852242004199646256490058638223573886460183732519846513505548023665808014529922742184067286016118527849236100081642061766006785996191230645919594682803723535541859620479499936497783752340921574647019097368961675674399831332665516439740544760131914838544028253098370146409271471104705922847058011815289407479787753721404192857377668490103658631910742742558428384301358440183094475411562785862628442746786994877506504199344138297254630656723381824707557312098312778572121102166820045970832814260266122169441951674314352213184186236631395106968704710206651278427217824355194334913456963281969296314201495928926989811857095134311654392102238643491004584800460915074578417041877764413185612173267446549051939473839023005536420833870624252150150072537392804257722518413611125378888984720155538556150851453798167064320985858850798962617410724850888147796047124065383046447814528538196086308944964061603115364644881677904278269788197381224198145713252760824576860039075398115486470969015936975016263903169053882082011050911733770169520446137014447391124130050853214104240293798776739585229056718120486967963801663369654218803207989276480976240869865592501198244549499209032871547239033193259330267158769176590120738706280143025848282002673897624101727017326061844572382640753364277636575393777371478553536020977798522880745574937860980945748124851642201061788860561911109367059350549405298953146354125793988754572560091899517596779298004444881102688050031382184756784983635365283041031549064436924932289578179812295537007915048011469213753668227093323275178705051827735739008917787315305218846671076250024544811522143736189385099949062040109285744025570601468628961131786431816887353286494297259069806184396626860073832716923920775895169081162432420117227310011840353416029887173546580036329466777585600869844090261554017023126044604057706025399079336066533723252358336022035497990872138740977792030162296929773946098137190020446759229579696066118728877984920051822368166403591470870080571579386841892075893898156314870426426380661470775700283217)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [69453588510943372952316738626737195389508414288030551363996447442236289621339819632357941884775152324,568963797081648111225378722830231104630852929847546288750864458528944857188543416394653520814877576379078,38483182627596004523142909570385689818711870479468227940287549842404041556606115068140913883865118200903818656458,1419778842146177937891293937540009178665981601417629824966823391326892148315833494105319685764784745672748132017632852044379089648341,4660951431708335000429665834709116595756584023854811734441384113118124226535349864440939585443505972583709399,15577653234929713199536579652270812,38182514079275919992080814058907674289241679473155335974307707423032070406725178713157000411988185341308228975337,38483182627596004589929172087745329347647158325665611897839994215046899788495838298689117934317631060022086712042,38182514128554680690687431490539922396919603285602315921173192198758653545204558551930048891317351036474307492587,4660951431708335037099797403588942107813059810031754956459156729879167651844453980230841985576684398475066093,69453588567983864284600727741375190448979420993395676247401371816491833969710849860140101715309476592,4660951431708335020801022855188216927587976907532652315994888218383992886989757050787516274223231400767765233,38483182627598191940749828904793679156933160184090989145017941355440101042860917652063905618011693641638890027762,573444107586085859280252092306079211256016946878147984577162544492101187464016651340581272513070613248755,568963797815958862357137127981762725273963144863807584229053507565351149744837263253203291520868450155252,38483182627596004523142909571903451767430438771535027762870741810048089544333991686226304974207799902089058040565,568963797081648111225378722830231104630852929847546291744020302464376574146508485647956828459417504692982,38182514079275920859862223997091228192784582507595689836194527361639162709341214258750071546642572190088331115256,5366550819054694341215282155347529623009197318561474201121745638528069422440350497516119966056856397791068845731928455929,2384667895700080274989081549752776407117890502660176388828877750054466034181369025527022411005754975177965830463958642351338871175933,2582562669242502894328731743898765702053351263441396585675401914727139127449889316248589096511665770441016744641734753029,69453588510943373620190712387367767949060078473422222653935328431996935969859699302265019125836397319,299840463885652532904377096,28337477643101929257737,38182514079275919992080814058907770631878759006203969782105572144084412597677886359771699999517584836654140603148,38182514128554680623901168974698044816702883731471731786203939793759843301042711939467235931207519878541278821293,8478221253777267206099686250770218378090420962903222910355002211920560591330025393865812412054502,2965865385520771511769544800125979521093298964290555345187605902719375020533772773195683985083802212005030587047224654823,69453588510943372952316738626737195389508414288030552095282440432320048691659642949374746846898011113,4660951429520617020325451155462613253939411966480145542545872618650013706751317820742115438401927432020016107,123562493667446500623041297429018468053506400158169458318859542644424643671682266642171265709981878948231209362091506979034930251994249673710,4660951431708335016726950902326561290695580440783764374348616376342166101964101308060930720450539782171376624,142242973697415079929322840031750831090,8478221253777267206093351883146651688933639114110534192226956298900219387060651677173286550223860,774433390889066041619394599931192356496650218971221329774514253961472455683821406999105183360321038776248469851762352710318111318207136278887423]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 2297323654514089957927151268774653109699496368276555257737587166687968847461544700083095479538754320506627920284085211674091260976612299171752497140700608060528369133342762459365669393957406788614980837255389365032522844216317072121325576927278717404300848228294445853114281539056765142706959070360327136125065956656199679036917706269988771911254395873539278317369555488900766896097068460695459764069670630262701459734712928861921342201000686474467660480801167572310295042250899501122656287044145464138438297587993490139753552320661842750566079971732261372064281824213266824651415532016487818972064625867977310799646258511398915294284704764782830833145351766973596692044847762503357251433115621410378375462577163382972742676263964175785086648385886653934949572639284510464053397777058261402005843679484470103979326416208211975582516160705766568651079000508891489281776051994914756708552890793088041047970110527048079927398424163687249143674443790568571087316361205335841242627500778418175185067134224174005865904872091164620487215647251583060858195535327851437894680290754087637896944132048950991640476222557358361402453845570013201870285647581765779487252406171200131734546481549793479578599489446807517946355483512364513364368395193959471437801606815586061886780841468224376328368304968335818367268423271264504478989044750632974052390748857600828099359729511611567992642886981998916429156958904200755142639039045092768482383865838187199853392927998680357192882049322066751135352270400170589751569447431060114052843050064518712145983221407888951931012254379271082223697791465522265091390441033316289594579866584470260246716340602667360039000096885031050375053360577409105097430174427977084641730767758328088884091557023549048376998393632109297453921042569704846337447144845461218075257782065374700058056552238919081347067628910295173435534424156164876811836846058336895852552474350585235570163735553906523893417358573354230401412556770371846736258533314995428957347820690488167117191425070835728677748129618302954832538091145252968179787305069235786933870513761344141472774650633939430803715815293711302829754180608302775558560382315115155040439739819813845811699815419607800842707981731308436088957311394228324209895608766157495599817392281963160504802519520803239785338604999203154291466868161755815504413075657956021801038615063952350897593485489261889857282339251387694692662585777459088835740109193941109485459918518755977633947147625901780877413683283123672039347518366209538542950158315847600438368723680305053380072625130270705319976803104529748693473429759808483717757622268995964435558430787690359025626701339625114934674520127743897094615172355888126482963969428190815075660678089636347854233335286511707217662223787409798653021451879312394103504666541071559090882895596425485690220712894208830697662302666515862627594156553014376427655528764291602674145514926585694133265642672114271232211891982101367103917411711270949731231640)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [568963797081648111225378722830231104630852929847546291744020168627238275738359543941163230271192151735316,17363644250171410975505425225268518,8478221260739914251304102181501005189735933234791157332704516158160367376510254748086161406803362,38182514128554680623901168973180282867984315439427969830965829623337727991779192970758589718308471494279075839395,69453588510943372952316738626737370635744371622793496102723236892286985190547073577363377014704291238,568963797815958864346551623819160203350681731774042144571013108149205113044701182556586738204752623025576,4660951425692861433088650390269925316502024217073694031700129070165412211932552190172495937384802997116190121,1708154090536852597520946979571300299663351434813479670994919227261843669825691534100497092196194464844760982258796508740827499052460,312791155594304672813139312128019634163259407572511570518199998053163816495520402170553678300347039535155254579543472,312791155337428336575126028770571667777467838244088512301930816999544622299920539101035270389064761355415489960066483,299846810304397763133062580,69453588567981377546683206882095372269734400895776942836139854957735915354369753796758590292985232821,38483182627596004523142909570385689818711870479491265807632631639625974235070472717517658761308751517826855058870,4660951429520617020318487962308567871137413098508719047963817466476533660499223164087327567165992479838289335,4660951431434895285034353079883213655255660064733593015488902405434773788132505405368997649895113511495908797,21156353386432479379452751848394661167453410643472658319813176717258631485010550802787995728907341807925745074532531476479424,20991059129802324648730978810464316885803626211862305394715037491304919177250446155423066302457322226551830225098245681561059,8478221260242591014894315539345622941589112394690701181907168440720022241860866647580018347195898,38182514126311107825648864588270320200966837506894381709335229649221225762906177736287866553098768432907312807422,568963797281905065372315055641076559870088925041341780548488530800415024032375993985592803008642539437567]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1218505518737533919629897413831962308896612545219324138545162548633656175632546401157476741665329838039103092623906157610234607595672401819593101091010382384643745724485642035826451623978229829252348571758546541868051540881794276068818785059726226396958460338675319144085053365275403258581419557983262467862049993489370146644274109959109413204853610065365178140172159461882192666512898591601669246204223386028232217080940273216521067604824669350078613506161474506535767117043308767859660193447452923057756530126434041063483867363459951984121394229345266790272961828811262845585991070368628824181665673781480477309488420428536439081713807841395670288127382050551551419680871973047020385060226952019813507227576448822708396233692908227075192198028179443209820952628955418914284756608521070950872930367332516260505659630037331733803830306566215842224276566397723880690625133444571550711918652980335030639383502765728759698121004501832234615658354980951900796331861214197868332968878930871355536005313666583082155342510822223947929997161423120995675787386435362965460800838642334507387547233123611141425998411779410580285930105669074254156165828914429145789082223863970842776082480181088374435083289872255701686734486754130756579736425423383622879233388351787654904204317738735701391885188597770212926298541637818974503471020062921538690521236097714221258375601111294430691045685137823554125251826239967989661041691322271586623780745929482532921871594789010056057686655391999044151997997119355383511212491247996510476387735174255569261682128397737272373237662569001251652786356508884329061964491223132628324501823941411551422019729210289036696144055889034643214998294531463733541579573612941890426564664274691561922137865128332440598579146246122099455291380335047529586519597291289720548909227229132312933290556762290124902653415553694767809520675562202927144792760479709437635960938289958685430269321049262396738228436762809592851940378787979264435117080653222752039119167402657687373483161956588587312379351272182129577183090227899768059380900940465981867162466405405388266302508061079411908266544268476479331373501014757357215144886177781908785590348430393269529327040333043196086933919482134913827881122698839430926296407486781866477055771650919139452397151125772530817297251324541184139009208588396452800228933375988315968413133360909895361696029683049202630917627936502547923959227062554168198615531201344523777069642673894302155962435771013206930572022552053919150182275283477810890041038768513940229851735121725348157312594838713445945944298210838216538769020479287984012393646084339019371229295829449156578076791814513067694514134550981258518550484103723614133247577642417466410873535093378211057897009973377359545720194355254192219030163862287685250301786135429802776274694386129589003879933489324878976682802586969562549681234513787721776953347024)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [126335341539640235991676924871603105911178162001361763693331099024574304971807791570337688]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 409 s23 15872 (Replay.Compact.unpack 409 15872 191047104913806358972977805095993137563501106136278081426326243324446200378628632670357643896378974034416748265963636306435173302942154991502191645765288814088925926512075885966774376610604880056313555497986131397609321584400995652948489280912165284756847099366215374196424850084061834051746636459378430400445319230571522780950921495341324893370199051216464203946109919171579649367013936739039782399258264649865054555463881395628298017617730718069053492603017810827489815988681280831845349234826626618044563939759818641729741960909741974487829739906245092617937567695256963208482413724385243223078373128957529800302747313683418218075444039363284062421314806591382568570877831411377679942579688703667144792985931963829008077743843734873715607004147861723028582179060886645012540971016061803826069585688184216829716249911125523138233026955981563848264191246297941415776569365635225668442121949243928996117880319278851385429253330341092745701640921630282257632019802900329883784701869275562037104366895458181963318445413911473231735875691438503120171505386997018190762702978968348201039819386721284254664747840004274781432269326383425790971236127256281757128683294616718579103680651290045147127254092593667141125579584446024909743508999917403460092511930022204252358205825721423197666619340801093453420163246837519141943217504478334211979762605914706561053279476491670906609392976669705050699349659769443522866835797993442975233969935744118883221724182024543017498612528387635824072516889839174768196136179980473250200633262413113390465552436655815055129275409230106011081276121008223789343626472953260995446734523064198625694715730173975348756659572050630477197463787976266672498444663151699243983037859205814423541819557816992778933685413459620216394530293295799449440967347808383647353507808585423603217001003936110180234715346831670578965877252247019951109536515826710224016883776727740241485311831391722570613942834154379442449203316188461587231568433697618104075997915346602730724641406196510577144227379957505545841117473455996930707450392019194837174119131199959235072558636141565431138872250469531048618547783236357070742574509206011519660141310287152046951337866627226480362271478276000507629511509287987271823527852331792218310413288401861)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525367594646634391879435199882443980350575653200920818903405241225707528 := by
  have h := step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))))) 16280
  rw [show get s24 16280 = 32566525367594646634391879435199882443980350575653200920818903405241225707528 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525367594646634391879435199882443980350575653200920818903405241225707528)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b23 : f 23 = false)
    (b36 : f 36 = true)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = false)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525367594646634391879435199882443980350575653200920818903405241225707528 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525367594646634391879435199882443980350575653200920818903405241225707528 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=46 ∨ z.val=73 ∨ z.val=77 ∨ z.val=99 ∨ z.val=112 ∨ z.val=123 ∨ z.val=124 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=182 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b23,b36,b38,b49,b56,b61,b62,b63,b65,b76,b77,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b62 : total t p u 62 = false := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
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
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = false := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b23 b36 b38 b49 b56 b61 b62 b63 b65 b76 b77 b86 b91 b112 b113 b125 b127

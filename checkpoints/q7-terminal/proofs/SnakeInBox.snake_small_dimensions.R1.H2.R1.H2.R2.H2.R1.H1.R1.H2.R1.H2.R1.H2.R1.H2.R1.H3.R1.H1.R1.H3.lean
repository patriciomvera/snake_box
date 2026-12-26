import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72020360470531) (leaf 72022507954179))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (leaf 4334095))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 7147429601283)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (leaf 643768717489364360317315907589))) (.fork (.fork (leaf 8246941245443) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 21441483431939) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 39035280089091)) (.fork (leaf 13745036271623) (leaf 40133315338247))) (.fork (.fork (leaf 13745036271621) (leaf 40133315338245)) (.fork (leaf 40133852274697) (.fork (leaf 653673446877058986332691415044) (leaf 653673445696395303623195672580)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 18] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 20, 68] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535120011273) (leaf 4227337)) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 25839664226311)) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)) (.fork (leaf 668530539777937239348428750854) (.fork (leaf 44535522664463) (leaf 4260111)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292879) (leaf 4309263)) (.fork (leaf 4342031) (leaf 18143082831881))) (.fork (.fork (leaf 26939175854089) (leaf 44531361898505)) (.fork (leaf 79716807745551) (.fork (leaf 79716807745545) (leaf 79720029102097))))) (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)))) (.fork (.fork (leaf 673482904471784551806394269704) (leaf 53331750035473)) (.fork (leaf 4227345) (.fork (leaf 4342033) (leaf 4374801)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29139004497941) (leaf 46732801122309)) (.fork (leaf 683387635040034771392100712452) (leaf 64327134912533))) (.fork (.fork (leaf 4276501) (leaf 47830836371463)) (.fork (leaf 688339998553290462583100424198) (.fork (leaf 4210967) (leaf 4260119))))) (.fork (.fork (.fork (leaf 4276503) (leaf 4325655)) (.fork (leaf 84114854322197) (leaf 35737953378329))) (.fork (.fork (leaf 85216110813211) (leaf 85218258296859)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4243739)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (leaf 4374811))) (.fork (.fork (leaf 18143888236565) (leaf 51129505521691)) (.fork (leaf 703197093815532109814848192524) (.fork (leaf 4374813) (leaf 34636831121435))))) (.fork (.fork (.fork (leaf 52229017165851) (leaf 17044242358287)) (.fork (leaf 52228882915343) (leaf 708149458509379421723259224078))) (.fork (.fork (leaf 4292895) (leaf 4342047)) (.fork (leaf 35736342749209) (.fork (leaf 53328528793625) (leaf 53330676293663)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35736342732825) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53328528744465))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 713101823203087120943374598160) (.fork (leaf 70925010083873) (leaf 4227361))))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54429248413699) (leaf 29140078338053))) (.fork (.fork (leaf 727958917284696616160911966214) (leaf 727958917284660587363893002246)) (.fork (leaf 727958915513773156287776047110) (.fork (leaf 34638307647527) (leaf 4260135)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 27, 3, 83] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 4309287)) (.fork (leaf 4358439) (leaf 4374823))) (.fork (.fork (leaf 32438747504683) (leaf 737863646672391243276268879882)) (.fork (leaf 4210987) (.fork (leaf 4243755) (leaf 95111044505643))))) (.fork (.fork (.fork (leaf 95111849812011) (leaf 95115071037483)) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253)))) (.fork (.fork (leaf 95111849812005) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 34637770711055)) (.fork (leaf 61027123585039) (leaf 747768376060085868192602603534))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 747749031476021552104815771662) (leaf 4309295))))) (.fork (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 35737416605713))) (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64329148178483) (leaf 4243763)) (.fork (leaf 4276531) (leaf 762625470141591779518863147028))) (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))))) (.fork (.fork (.fork (leaf 66528305684533) (leaf 4227381)) (.fork (leaf 4276533) (leaf 34638441930775))) (.fork (.fork (leaf 31339772698647) (leaf 34638307680279)) (.fork (leaf 34638307581975) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274276886)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 57, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 11] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [28, 19, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 767577834835439091427274276902) (leaf 35738356228151)) (.fork (leaf 35737953558581) (leaf 66524279136309))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524279119897))))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 772530199529254877038446444568)) (.fork (leaf 70926620696633) (leaf 4374841))) (.fork (.fork (leaf 34638576115739) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 35738222026797) (leaf 33539064504365)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20, 12, 60, 92] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 33538661785629))) (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356244527) (.fork (leaf 69823350956091) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 69823216672815)))) (.fork (.fork (leaf 70927023349823) (leaf 35738356228129)) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))) (.fork (.fork (leaf 4292929) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (.fork (leaf 42336097181701) (leaf 46734412128261)) (.fork (leaf 802244386511814691661852196868) (.fork (leaf 51132995575877) (leaf 4391237)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (leaf 56630687899719))) (.fork (.fork (leaf 807196751205625974773244248070) (leaf 44535523123271)) (.fork (leaf 4260167) (.fork (leaf 4309319) (leaf 4342087))))) (.fork (.fork (.fork (leaf 48933166948361) (leaf 57730333745161)) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 62129454063689) (.fork (leaf 66527500640329) (leaf 50033081294923)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 817101480593356629586108497930) (leaf 44535523156043))) (.fork (.fork (leaf 4243787) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4342091) (leaf 4391243))))) (.fork (.fork (.fork (leaf 51132458688581) (leaf 59929625469003)) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 54] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4309325)) (.fork (leaf 4342093) (leaf 61028197556295))) (.fork (.fork (leaf 61029271330891) (leaf 52232104534031)) (.fork (leaf 61028197556239) (.fork (leaf 61029271330831) (leaf 827006209981051255051862458382))))) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)))) (.fork (.fork (leaf 53332689952847) (leaf 62129856716879)) (.fork (leaf 44535523156041) (.fork (leaf 53331750412365) (leaf 62127843434573)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 55] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53331750412361) (leaf 62127843434569)) (.fork (leaf 62128917192783) (leaf 53331750412305))) (.fork (.fork (leaf 62127843434513) (leaf 53331750395977)) (.fork (leaf 62127843418185) (.fork (leaf 44535388905489) (leaf 62128917192781))))) (.fork (.fork (.fork (leaf 53331750395921) (leaf 62127843418129)) (.fork (leaf 62128917192777) (leaf 53331750363153))) (.fork (.fork (leaf 62127843385361) (leaf 62128917192721)) (.fork (leaf 836910939368709853920291733522) (.fork (leaf 4391251) (leaf 64327672045651)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 51132995624981) (leaf 841863304062557166928214392852)) (.fork (leaf 841863304062539150880236142612) (leaf 53332555800661))) (.fork (.fork (leaf 66528305946709) (leaf 4391253)) (.fork (leaf 846815668756404478286534066198) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756404478836625522758))))) (.fork (.fork (.fork (leaf 846786653651262990050518417430) (leaf 53332690018391)) (.fork (leaf 53332287348821) (leaf 66526426882133))) (.fork (.fork (leaf 53332287348809) (leaf 66526963769431)) (.fork (leaf 53332287348761) (.fork (leaf 66526426882121) (leaf 53332287332425)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (leaf 66526963769417))) (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 52233044189211) (.fork (leaf 51133398278171) (leaf 51133398212635))))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 52232909840411)) (.fork (leaf 67626072629275) (leaf 53332555817045))) (.fork (.fork (leaf 53332555817037) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 68725718556749) (leaf 51132995575837))) (.fork (.fork (leaf 68725718556701) (leaf 53332690034775)) (.fork (leaf 53332690034767) (.fork (leaf 69825498701915) (leaf 53332690001999))))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 69825498701903)) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 69825364418639)))) (.fork (.fork (leaf 70927023611999) (leaf 53332555800609)) (.fork (leaf 53332287299617) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296))) (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4391265) (leaf 124801482793059)) (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4391267)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 61029942616163) (leaf 57731273482311))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 66528037642343) (leaf 62129454243913))))) (.fork (.fork (.fork (leaf 66527500755017) (leaf 66528037642341)) (.fork (leaf 62129454227529) (leaf 66527500738633))) (.fork (.fork (leaf 66528037642313) (leaf 891386950410702958152473182248)) (.fork (leaf 70926621089897) (.fork (leaf 4227433) (leaf 4260201)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 59930565173323) (leaf 67627415068771)) (.fork (leaf 61030076801099) (leaf 67627146567755))) (.fork (.fork (leaf 67627146567723) (leaf 62129722712109)) (.fork (leaf 68726792478765) (.fork (leaf 59930564993069) (leaf 62129722662957))))) (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (leaf 68726792233005))) (.fork (.fork (leaf 901291679798411096616602468428) (leaf 4227437)) (.fork (leaf 62129856929871) (.fork (leaf 69826572574823) (leaf 69826572574799)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 69826438324303) (leaf 69826438324271))) (.fork (.fork (leaf 69826438291535) (leaf 69826438291503)) (.fork (leaf 69826438094895) (.fork (leaf 70927023743087) (leaf 911196409186092209084383756336))))) (.fork (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)))) (.fork (.fork (leaf 4227441) (leaf 4334095)) (.fork (leaf 4358513) (.fork (leaf 67627817787491) (leaf 67627952005219)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65428660183123) (leaf 67627683438643)) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))))) (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 68727329169461) (leaf 921101138278638931019851006004))) (.fork (.fork (leaf 4227445) (leaf 4325749)) (.fork (leaf 69827109511283) (.fork (leaf 66528440377431) (leaf 66528440377399)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (leaf 66528440279095))) (.fork (.fork (leaf 69826975260759) (leaf 69826975162423)) (.fork (leaf 69826975031351) (.fork (leaf 70927023808631) (leaf 66528440393785))))) (.fork (.fork (.fork (leaf 70926621122665) (leaf 66528306077785)) (.fork (leaf 66528306077753) (leaf 66527500640313))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4301323)) (.fork (leaf 69827377979507) (leaf 69827377979499))) (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 137997233135739) (.fork (leaf 137997098901619) (leaf 137997098901611))))) (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 69827243696219) (leaf 69827243696187))) (.fork (.fork (leaf 137997233119347) (leaf 69827243630683)) (.fork (leaf 69827243630651) (.fork (leaf 137997233119339) (leaf 137997233119323)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997233119291) (leaf 70926889492573)) (.fork (leaf 940910596906454227163330347068) (leaf 4243837))) (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728959) (leaf 69826975096895))))) (.fork (.fork (.fork (leaf 69826438225983) (leaf 945862961526514563876414799934)) (.fork (leaf 4235779) (.fork (leaf 4325759) (leaf 70927023841393)))) (.fork (.fork (leaf 70927023841377) (leaf 70927023841345)) (.fork (leaf 70927023808625) (.fork (leaf 70927023808609) (leaf 70927023808577)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [64, 54, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [55, 47, 31] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (leaf 70926889590897))) (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241))))) (.fork (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (leaf 70926084087873))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (leaf 960700713901814876047806603268))) (.fork (.fork (leaf 4473221) (leaf 83022322917507)) (.fork (leaf 83022725570691) (.fork (leaf 109411004637315) (leaf 91819355463811))))) (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4407687) (leaf 4473223)))) (.fork (.fork (leaf 84122371432583) (leaf 110510650499207)) (.fork (leaf 110511187370119) (.fork (leaf 84122371432581) (leaf 110510650499205)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110511187435657)) (.fork (leaf 88520954880137) (leaf 119310501748873))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 95117487743109))))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062)) (.fork (leaf 4456847) (leaf 88520417943569))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))))) (.fork (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 4506001) (.fork (leaf 4571537) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136283269)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 100615582834823) (leaf 118207768879239))) (.fork (.fork (leaf 118209782161559) (leaf 1005271996146404660473263865878)) (.fork (leaf 101717107744919) (.fork (leaf 4456855) (leaf 4522391))))) (.fork (.fork (.fork (leaf 88520954912905) (leaf 119307817394325)) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 4424089)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (leaf 4571545))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4571547) (leaf 88521223397525)) (.fork (leaf 88521223397517) (leaf 121506840682651))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4489629)) (.fork (leaf 4522397) (.fork (leaf 88521357615255) (leaf 122606352326811)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 1025081454921766890906921844766)) (.fork (leaf 88521357598865) (leaf 88521223381137))) (.fork (.fork (leaf 1030033819615609698666218127392) (leaf 4424097)) (.fork (leaf 4522401) (.fork (leaf 4571553) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (leaf 99517413499013))) (.fork (.fork (leaf 125906229502117) (leaf 100617059360903)) (.fork (leaf 1044890913106860332580175134758) (.fork (leaf 105015642808487) (leaf 4456871)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 1054795642494563965795006758954) (leaf 4506027))) (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805))))) (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029)))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 131403384741935)) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4489647))))) (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 132503030833297) (leaf 102816619602099))) (.fork (.fork (leaf 133602945179827) (leaf 101717107974323)) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (leaf 4424117))) (.fork (.fork (leaf 4440501) (leaf 4522421)) (.fork (leaf 100617327796375) (.fork (leaf 135801968418967) (leaf 1084509830141125496230477217846))))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 136905775063223)) (.fork (leaf 101717107974297) (leaf 136901614297269))) (.fork (.fork (leaf 106115288719513) (leaf 136901614297241)) (.fork (leaf 136901614280857) (.fork (leaf 136902151184537) (leaf 138001260109979)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103916399665325) (leaf 139101174472877)) (.fork (leaf 103915996946589) (leaf 139100905971885))) (.fork (.fork (leaf 139100905906333) (leaf 105015911309487)) (.fork (leaf 105015642808479) (.fork (leaf 1104319288916514748262167855166) (leaf 4555199))))) (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 114912724066501) (leaf 121510330736837)) (.fork (leaf 4424133) (.fork (leaf 118211393167559) (leaf 127007486189767))))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 118210990497927)) (.fork (leaf 114912858284231) (.fork (leaf 128106595131529) (leaf 1129071441495734758279226654792)))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132506789224649) (leaf 136904835801289)) (.fork (leaf 4424137) (leaf 4456905))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4587977) (.fork (leaf 120410416455883) (leaf 129206509478091))))) (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)) (.fork (leaf 4407755) (leaf 4489675))) (.fork (.fork (leaf 4538827) (leaf 4587979)) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (leaf 131405532717255))) (.fork (.fork (leaf 113813078204559) (leaf 131405532717199)) (.fork (leaf 131405532684431) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350))))) (.fork (.fork (.fork (leaf 132507191877839) (leaf 114912858317001)) (.fork (leaf 132505178595533) (leaf 114912858316945))) (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132505178595473) (.fork (leaf 132505178579145) (leaf 114912724066449)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132505178579089) (leaf 132505178546321)) (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242))) (.fork (.fork (leaf 4522451) (leaf 4587987)) (.fork (leaf 121510330671189) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034913876))))) (.fork (.fork (.fork (leaf 4424149) (leaf 4473301)) (.fork (leaf 4522453) (leaf 4587989))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)) (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 119311441764553) (leaf 136903762043093)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311441764505) (leaf 136903762043081)) (.fork (leaf 119311441666201) (leaf 136903762043033))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 121510733373595))))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 122610245001371)) (.fork (leaf 120410684874907) (.fork (leaf 138003407790235) (leaf 139103053766861)))) (.fork (.fork (leaf 139103053717709) (leaf 139103053717661)) (.fork (leaf 139103053652125) (.fork (leaf 122609976598687) (leaf 1183547452611514839356069363806)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4587999) (leaf 4563499)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 1198399711211152762293703704676))))) (.fork (.fork (.fork (leaf 4440549) (leaf 4555237)) (.fork (leaf 131407277777123) (leaf 135805190037671))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 136904835915977) (.fork (leaf 136905372803301) (leaf 132506789388489)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 136905372803273)) (.fork (leaf 1208304440340565946931072008296) (leaf 141303956250857))) (.fork (.fork (leaf 4424169) (leaf 138004750229731)) (.fork (leaf 131407411962059) (.fork (leaf 138004481728715) (leaf 129207851638955))))) (.fork (.fork (.fork (leaf 132507057873069) (leaf 130307900154029)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 132507192058063)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507192058031) (leaf 132507191861423)) (.fork (leaf 131407411798191) (leaf 131407143362735))) (.fork (.fork (leaf 141303419363561) (leaf 141303419363537)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))))) (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))) (.fork (.fork (leaf 4489713) (leaf 4530727)) (.fork (leaf 4588017) (.fork (leaf 138005287166179) (leaf 135805995344083)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 128, 104] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 139104933028083) (leaf 136905641320661))) (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483601589) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664461525)) (.fork (leaf 139104664330421) (.fork (leaf 141304224751861) (leaf 136905775538391)))) (.fork (.fork (leaf 136905775538359) (leaf 136905775440087)) (.fork (leaf 136905775308983) (.fork (leaf 135805995245751) (leaf 135805189939383)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1242968575345848894931856703606) (leaf 4522487)) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4555257)) (.fork (leaf 4588025) (leaf 139105067229403))) (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304224768245) (leaf 141304224768221)) (.fork (leaf 139105067245789) (leaf 141304224719069))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4489725))))) (.fork (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 141304224686273) (leaf 1267728283084202655529647472768))) (.fork (.fork (leaf 1267728283084220669928156954752) (leaf 1267728283084220674326203465856)) (.fork (leaf 4424193) (.fork (leaf 4489729) (leaf 4555265)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4588033) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))))) (.fork (.fork (.fork (leaf 1302559) (leaf 1318945)) (.fork (leaf 1368103) (leaf 1400875))) (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1663051))) (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525))))) (.fork (.fork (.fork (leaf 1826911) (leaf 1876069)) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999)))) (.fork (.fork (leaf 1974385) (leaf 2007157)) (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 96216998600721)) (.fork (leaf 137998441078801) (leaf 138000454344751))) (.fork (.fork (leaf 138000722780211) (leaf 117110135758901)) (.fork (leaf 138000991215671) (.fork (leaf 138003004481621) (leaf 138003138699351))))) (.fork (.fork (.fork (leaf 9664815120) (leaf 11274616843)) (.fork (leaf 11275427880) (leaf 12214255627))) (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 14362001419) (.fork (leaf 92368640737296) (leaf 11275493416)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 22 60 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),(uniqueC h sub rfl (by decide) 25 41 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),(uniqueC h sub rfl (by decide) 42 60 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 19 0 (by decide))⟩,⟨(jointC h 4 1 19 0 (by decide)),(jointC h 4 0 26 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 1 41 0 (by decide))⟩,⟨(jointC h 4 0 42 0 (by decide)),⟨(jointC h 7 0 19 0 (by decide)),(jointC h 8 1 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (.fork (leaf 12080930868) (leaf 12215148598)) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 95668786282536))))) (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616)))) (.fork (.fork (leaf 112161460944936) (leaf 113260972589096)) (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 123156577386536)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 19 0 (by decide)),(jointC h 16 1 19 0 (by decide))⟩,⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩,⟨(jointC h 16 0 41 0 (by decide)),⟨(jointC h 16 1 41 0 (by decide)),(jointC h 19 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 19 0 25 0 (by decide)),(jointC h 19 0 26 0 (by decide))⟩,⟨(jointC h 19 0 32 0 (by decide)),⟨(jointC h 19 0 32 1 (by decide)),(jointC h 19 0 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 37 0 (by decide)),(jointC h 19 0 38 0 (by decide))⟩,⟨(jointC h 19 0 41 0 (by decide)),⟨(jointC h 19 0 42 0 (by decide)),(jointC h 19 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131952670539816) (leaf 136350717116456)) (.fork (leaf 138549740404776) (leaf 116559910174766))) (.fork (.fork (leaf 123157382692916) (leaf 13087719478)) (.fork (leaf 113261912113206) (.fork (leaf 123157516910646) (leaf 14228676692))))) (.fork (.fork (.fork (leaf 14362894422) (leaf 117661971955796)) (.fork (leaf 131955623329876) (leaf 136353669906516))) (.fork (.fork (leaf 131956428636256) (leaf 136355548954736)) (.fork (leaf 2482187) (.fork (leaf 2531339) (leaf 2891787)))))) :=
  ⟨⟨⟨⟨(jointC h 19 0 55 0 (by decide)),(jointC h 19 0 59 0 (by decide))⟩,⟨(jointC h 19 0 61 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 47 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩,⟨(jointC h 26 0 38 0 (by decide)),⟨(jointC h 26 0 47 0 (by decide)),(jointC h 32 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 1 42 0 (by decide)),(jointC h 41 0 42 0 (by decide))⟩,⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 47 0 55 0 (by decide)),(jointC h 55 0 59 0 (by decide))⟩,⟨(endpointC h 4 0 22 0 (by decide)),⟨(endpointC h 4 0 25 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3022859) (leaf 3088523)) (.fork (leaf 3285131) (leaf 3350539))) (.fork (.fork (leaf 3350667) (leaf 3530891)) (.fork (leaf 3580043) (.fork (leaf 4071563) (leaf 4137099))))) (.fork (.fork (.fork (leaf 4169867) (leaf 24764350480)) (.fork (leaf 2482339) (.fork (leaf 2531363) (leaf 2629795)))) (.fork (.fork (leaf 2891811) (leaf 3022883)) (.fork (leaf 3088547) (.fork (leaf 3350691) (leaf 3514531)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 1 59 0 (by decide))⟩,⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩,⟨(endpointC h 4 1 25 1 (by decide)),⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 61 1 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩,⟨(endpointC h 16 1 22 0 (by decide)),⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩,⟨(endpointC h 16 1 59 0 (by decide)),⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3743907) (leaf 3842211))) (.fork (.fork (leaf 4071587) (leaf 4169891)) (.fork (leaf 17516789800) (.fork (leaf 18322096168) (leaf 19127402536))))) (.fork (.fork (.fork (leaf 20201144360) (leaf 20335362088)) (.fork (leaf 20738015272) (leaf 20872233000))) (.fork (.fork (leaf 21543321640) (leaf 22080192552)) (.fork (leaf 22348628008) (.fork (leaf 22482845736) (leaf 22885498920)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩,⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 1 41 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 1 61 1 (by decide))⟩,⟨(endpointC h 19 0 1 0 (by decide)),⟨(endpointC h 19 0 7 0 (by decide)),(endpointC h 19 0 13 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 21 0 (by decide)),(endpointC h 19 0 22 0 (by decide))⟩,⟨(endpointC h 19 0 25 0 (by decide)),(endpointC h 19 0 26 0 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 31 0 (by decide)),(endpointC h 19 0 35 0 (by decide))⟩,⟨(endpointC h 19 0 37 0 (by decide)),⟨(endpointC h 19 0 38 0 (by decide)),(endpointC h 19 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23019716648) (leaf 23690805288)) (.fork (leaf 24764547112) (leaf 25301418024))) (.fork (.fork (leaf 25569853480) (leaf 25704071208)) (.fork (leaf 26240942120) (.fork (leaf 26912030760) (leaf 27448901672))))) (.fork (.fork (.fork (leaf 27717337128) (leaf 27851554856)) (.fork (leaf 28791078952) (leaf 28925296680))) (.fork (.fork (leaf 29327949864) (leaf 29462167592)) (.fork (leaf 30670127144) (.fork (leaf 30938562600) (leaf 31072780328)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 42 0 (by decide)),(endpointC h 19 0 47 0 (by decide))⟩,⟨(endpointC h 19 0 55 0 (by decide)),(endpointC h 19 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 61 0 (by decide)),(endpointC h 19 0 62 0 (by decide))⟩,⟨(endpointC h 19 0 2 1 (by decide)),⟨(endpointC h 19 0 7 1 (by decide)),(endpointC h 19 0 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 13 1 (by decide)),(endpointC h 19 0 14 1 (by decide))⟩,⟨(endpointC h 19 0 21 1 (by decide)),(endpointC h 19 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 25 1 (by decide)),(endpointC h 19 0 26 1 (by decide))⟩,⟨(endpointC h 19 0 35 1 (by decide)),⟨(endpointC h 19 0 37 1 (by decide)),(endpointC h 19 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31475433512) (leaf 31609651240)) (.fork (leaf 33354481704) (leaf 33891352616))) (.fork (.fork (leaf 34159788072) (leaf 23690903604)) (.fork (leaf 28925411382) (.fork (leaf 33354596406) (leaf 2482371))))) (.fork (.fork (.fork (leaf 2728003) (leaf 2728131)) (.fork (leaf 2891843) (leaf 2891971))) (.fork (.fork (leaf 3022915) (leaf 3088579)) (.fork (leaf 3350723) (.fork (leaf 3530947) (leaf 3580099)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 41 1 (by decide)),(endpointC h 19 0 42 1 (by decide))⟩,⟨(endpointC h 19 0 55 1 (by decide)),(endpointC h 19 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 61 1 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩,⟨(endpointC h 26 0 22 1 (by decide)),⟨(endpointC h 26 0 55 1 (by decide)),(endpointC h 32 1 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 1 37 0 (by decide))⟩,⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 1 47 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 1 59 0 (by decide))⟩,⟨(endpointC h 32 1 11 1 (by decide)),⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3743939) (leaf 3776707)) (.fork (leaf 4071619) (leaf 4137155))) (.fork (.fork (leaf 4169923) (leaf 24764907604)) (.fork (leaf 25704431700) (.fork (leaf 20335738966) (leaf 33354858582))))) (.fork (.fork (.fork (leaf 21543780448) (leaf 29328408672)) (.fork (leaf 27449491568) (.fork (leaf 31476023408) (leaf 23691460728)))) (.fork (.fork (leaf 46843117578) (leaf 8176315)) (.fork (leaf 46977351692) (.fork (leaf 69532967613) (leaf 8782861)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩,⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 61 1 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩,⟨(endpointC h 41 0 62 0 (by decide)),⟨(endpointC h 42 0 22 0 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 47 0 31 0 (by decide)),(endpointC h 47 0 25 1 (by decide))⟩,⟨(endpointC h 55 0 11 1 (by decide)),⟨(endpointC h 55 0 41 1 (by decide)),(endpointC h 59 0 47 0 (by decide))⟩⟩⟩,⟨⟨(missingC h 4 (by decide)),(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 4 (by decide))⟩,⟨(missingC h 5 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 5 2 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 2 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 9077809) (leaf 47380054034)) (.fork (leaf 76915843779) (leaf 9684091))) (.fork (.fork (leaf 9979039) (leaf 10273987)) (.fork (leaf 10568935) (.fork (leaf 48051224604) (leaf 89131147981))))) (.fork (.fork (.fork (leaf 11175217) (leaf 48319692832)) (.fork (leaf 94097810129) (leaf 48453926946))) (.fork (.fork (leaf 96648258259) (leaf 48588161060)) (.fork (leaf 99198706389) (.fork (leaf 12404167) (leaf 48856629288)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 2 (by decide) (by decide)),(missingC h 8 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 3 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 3 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 3 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 3 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 3 (by decide) (by decide)),⟨(missingC h 13 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 14 4 (by decide) (by decide)),(missingC h 15 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 15 5 (by decide)),(missingC h 16 (by decide))⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 6 (by decide)),(missingC h 17 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 7 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 7 (by decide) (by decide)),(missingC h 19 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 104165368537) (leaf 48990863402)) (.fork (leaf 106715816667) (leaf 13321783))) (.fork (.fork (leaf 13616731) (leaf 13911679)) (.fork (leaf 14206627) (.fork (leaf 14501575) (leaf 14796523))))) (.fork (.fork (.fork (leaf 15091471) (leaf 50064736314)) (.fork (leaf 126179762923) (.fork (leaf 15697753) (leaf 50333204542)))) (.fork (.fork (leaf 131146425071) (leaf 16304035)) (.fork (leaf 50601672770) (.fork (leaf 136113087219) (leaf 16910317)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 19 8 (by decide)),(missingC h 20 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 9 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 9 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 9 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 9 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 9 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 9 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 9 (by decide) (by decide)),(missingC h 28 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 10 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 29 10 (by decide) (by decide)),(missingC h 30 (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 30 11 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 11 (by decide) (by decide))⟩,⟨(missingC h 32 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 12 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 12 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 50870140998) (leaf 141079749367)) (.fork (leaf 17516599) (leaf 17811547))) (.fork (.fork (leaf 18106495) (leaf 18401443)) (.fork (leaf 18696391) (.fork (leaf 18991339) (leaf 19286287))))) (.fork (.fork (.fork (leaf 19581235) (leaf 19876183)) (.fork (leaf 52212482138) (leaf 165376123659))) (.fork (.fork (leaf 20482465) (leaf 52480950366)) (.fork (leaf 170342785807) (.fork (leaf 21088747) (leaf 21383695)))))) :=
  ⟨⟨⟨⟨(missingC h 34 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 34 13 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 13 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 13 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 13 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 40 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 13 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 43 13 (by decide) (by decide))⟩,⟨(missingC h 44 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 14 (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 14 (by decide) (by decide)),(missingC h 46 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 46 15 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 15 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 15 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21678643) (leaf 21973591)) (.fork (leaf 22268539) (leaf 53286355050))) (.fork (.fork (leaf 184974304027) (leaf 53420589164)) (.fork (leaf 187524752157) (.fork (leaf 23186155) (leaf 23481103))))) (.fork (.fork (.fork (leaf 53823291506) (leaf 194907628323)) (.fork (leaf 24087385) (.fork (leaf 24382333) (leaf 24677281)))) (.fork (.fork (leaf 24972229) (leaf 25267177)) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 15 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 50 15 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 15 (by decide) (by decide)),(missingC h 52 (by decide))⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 16 (by decide)),(missingC h 53 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 53 17 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 54 17 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 17 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(missingC h 56 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 18 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 18 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 58 18 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 59 18 (by decide) (by decide))⟩⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 60 18 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 61 18 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 62 18 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 63 18 (by decide) (by decide)),(Wedge.Glued.capC h.sh (counters (t:=t) (p:=p) (d:=d)))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72020360470531) (leaf 72022507954179))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (leaf 4334095))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 7147429601283)))))) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (leaf 643768717489364360317315907589))) (.fork (.fork (leaf 8246941245443) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 21441483431939) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 39035280089091)) (.fork (leaf 13745036271623) (leaf 40133315338247))) (.fork (.fork (leaf 13745036271621) (leaf 40133315338245)) (.fork (leaf 40133852274697) (.fork (leaf 653673446877058986332691415044) (leaf 653673445696395303623195672580))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535120011273) (leaf 4227337)) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 25839664226311)) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)) (.fork (leaf 668530539777937239348428750854) (.fork (leaf 44535522664463) (leaf 4260111)))))) (.fork (.fork (.fork (.fork (leaf 4292879) (leaf 4309263)) (.fork (leaf 4342031) (leaf 18143082831881))) (.fork (.fork (leaf 26939175854089) (leaf 44531361898505)) (.fork (leaf 79716807745551) (.fork (leaf 79716807745545) (leaf 79720029102097))))) (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)))) (.fork (.fork (leaf 673482904471784551806394269704) (leaf 53331750035473)) (.fork (leaf 4227345) (.fork (leaf 4342033) (leaf 4374801)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29139004497941) (leaf 46732801122309)) (.fork (leaf 683387635040034771392100712452) (leaf 64327134912533))) (.fork (.fork (leaf 4276501) (leaf 47830836371463)) (.fork (leaf 688339998553290462583100424198) (.fork (leaf 4210967) (leaf 4260119))))) (.fork (.fork (.fork (leaf 4276503) (leaf 4325655)) (.fork (leaf 84114854322197) (leaf 35737953378329))) (.fork (.fork (leaf 85216110813211) (leaf 85218258296859)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4243739)))))) (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (leaf 4374811))) (.fork (.fork (leaf 18143888236565) (leaf 51129505521691)) (.fork (leaf 703197093815532109814848192524) (.fork (leaf 4374813) (leaf 34636831121435))))) (.fork (.fork (.fork (leaf 52229017165851) (leaf 17044242358287)) (.fork (leaf 52228882915343) (leaf 708149458509379421723259224078))) (.fork (.fork (leaf 4292895) (leaf 4342047)) (.fork (leaf 35736342749209) (.fork (leaf 53328528793625) (leaf 53330676293663))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35736342732825) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53328528744465))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 713101823203087120943374598160) (.fork (leaf 70925010083873) (leaf 4227361))))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54429248413699) (leaf 29140078338053))) (.fork (.fork (leaf 727958917284696616160911966214) (leaf 727958917284660587363893002246)) (.fork (leaf 727958915513773156287776047110) (.fork (leaf 34638307647527) (leaf 4260135)))))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 4309287)) (.fork (leaf 4358439) (leaf 4374823))) (.fork (.fork (leaf 32438747504683) (leaf 737863646672391243276268879882)) (.fork (leaf 4210987) (.fork (leaf 4243755) (leaf 95111044505643))))) (.fork (.fork (.fork (leaf 95111849812011) (leaf 95115071037483)) (.fork (leaf 95111849844781) (.fork (leaf 95111044505613) (leaf 95115071070253)))) (.fork (.fork (leaf 95111849812005) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 34637770711055)) (.fork (leaf 61027123585039) (leaf 747768376060085868192602603534))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (.fork (leaf 747749031476021552104815771662) (leaf 4309295))))) (.fork (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 35737416605713))) (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)))))) (.fork (.fork (.fork (.fork (leaf 64329148178483) (leaf 4243763)) (.fork (leaf 4276531) (leaf 762625470141591779518863147028))) (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796))))) (.fork (.fork (.fork (leaf 66528305684533) (leaf 4227381)) (.fork (leaf 4276533) (leaf 34638441930775))) (.fork (.fork (leaf 31339772698647) (leaf 34638307680279)) (.fork (leaf 34638307581975) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274276886))))))) (.fork (.fork (.fork (.fork (.fork (leaf 767577834835439091427274276902) (leaf 35738356228151)) (.fork (leaf 35737953558581) (leaf 66524279136309))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524279119897))))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 772530199529254877038446444568)) (.fork (leaf 70926620696633) (leaf 4374841))) (.fork (.fork (leaf 34638576115739) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 35738222026797) (leaf 33539064504365)))))) (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 33538661785629))) (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 35738356244527) (.fork (leaf 69823350956091) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 69823216672815)))) (.fork (.fork (leaf 70927023349823) (leaf 35738356228129)) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))) (.fork (.fork (leaf 4292929) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (.fork (leaf 42336097181701) (leaf 46734412128261)) (.fork (leaf 802244386511814691661852196868) (.fork (leaf 51132995575877) (leaf 4391237)))))) (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (leaf 56630687899719))) (.fork (.fork (leaf 807196751205625974773244248070) (leaf 44535523123271)) (.fork (leaf 4260167) (.fork (leaf 4309319) (leaf 4342087))))) (.fork (.fork (.fork (leaf 48933166948361) (leaf 57730333745161)) (.fork (leaf 812149115899509319876720754696) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)))) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)) (.fork (leaf 62129454063689) (.fork (leaf 66527500640329) (leaf 50033081294923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)) (.fork (leaf 817101480593356629586108497930) (leaf 44535523156043))) (.fork (.fork (leaf 4243787) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4342091) (leaf 4391243))))) (.fork (.fork (.fork (leaf 51132458688581) (leaf 59929625469003)) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117)))))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4309325)) (.fork (leaf 4342093) (leaf 61028197556295))) (.fork (.fork (leaf 61029271330891) (leaf 52232104534031)) (.fork (leaf 61028197556239) (.fork (leaf 61029271330831) (leaf 827006209981051255051862458382))))) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)))) (.fork (.fork (leaf 53332689952847) (leaf 62129856716879)) (.fork (leaf 44535523156041) (.fork (leaf 53331750412365) (leaf 62127843434573)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53331750412361) (leaf 62127843434569)) (.fork (leaf 62128917192783) (leaf 53331750412305))) (.fork (.fork (leaf 62127843434513) (leaf 53331750395977)) (.fork (leaf 62127843418185) (.fork (leaf 44535388905489) (leaf 62128917192781))))) (.fork (.fork (.fork (leaf 53331750395921) (leaf 62127843418129)) (.fork (leaf 62128917192777) (leaf 53331750363153))) (.fork (.fork (leaf 62127843385361) (leaf 62128917192721)) (.fork (leaf 836910939368709853920291733522) (.fork (leaf 4391251) (leaf 64327672045651)))))) (.fork (.fork (.fork (.fork (leaf 51132995624981) (leaf 841863304062557166928214392852)) (.fork (leaf 841863304062539150880236142612) (leaf 53332555800661))) (.fork (.fork (leaf 66528305946709) (leaf 4391253)) (.fork (leaf 846815668756404478286534066198) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756404478836625522758))))) (.fork (.fork (.fork (leaf 846786653651262990050518417430) (leaf 53332690018391)) (.fork (leaf 53332287348821) (leaf 66526426882133))) (.fork (.fork (leaf 53332287348809) (leaf 66526963769431)) (.fork (leaf 53332287348761) (.fork (leaf 66526426882121) (leaf 53332287332425))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (leaf 66526963769417))) (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 52233044189211) (.fork (leaf 51133398278171) (leaf 51133398212635))))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 52232909840411)) (.fork (leaf 67626072629275) (leaf 53332555817045))) (.fork (.fork (leaf 53332555817037) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741)))))) (.fork (.fork (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 68725718556749) (leaf 51132995575837))) (.fork (.fork (leaf 68725718556701) (leaf 53332690034775)) (.fork (leaf 53332690034767) (.fork (leaf 69825498701915) (leaf 53332690001999))))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 69825498701903)) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 69825364418639)))) (.fork (.fork (leaf 70927023611999) (leaf 53332555800609)) (.fork (leaf 53332287299617) (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296))) (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4391265) (leaf 124801482793059)) (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4391267)))))) (.fork (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 61029942616163) (leaf 57731273482311))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 66528037642343) (leaf 62129454243913))))) (.fork (.fork (.fork (leaf 66527500755017) (leaf 66528037642341)) (.fork (leaf 62129454227529) (leaf 66527500738633))) (.fork (.fork (leaf 66528037642313) (leaf 891386950410702958152473182248)) (.fork (leaf 70926621089897) (.fork (leaf 4227433) (leaf 4260201))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930565173323) (leaf 67627415068771)) (.fork (leaf 61030076801099) (leaf 67627146567755))) (.fork (.fork (leaf 67627146567723) (leaf 62129722712109)) (.fork (leaf 68726792478765) (.fork (leaf 59930564993069) (leaf 62129722662957))))) (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (leaf 68726792233005))) (.fork (.fork (leaf 901291679798411096616602468428) (leaf 4227437)) (.fork (leaf 62129856929871) (.fork (leaf 69826572574823) (leaf 69826572574799)))))) (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 69826438324303) (leaf 69826438324271))) (.fork (.fork (leaf 69826438291535) (leaf 69826438291503)) (.fork (leaf 69826438094895) (.fork (leaf 70927023743087) (leaf 911196409186092209084383756336))))) (.fork (.fork (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568)) (.fork (leaf 911196408632676376074215096368) (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)))) (.fork (.fork (leaf 4227441) (leaf 4334095)) (.fork (leaf 4358513) (.fork (leaf 67627817787491) (leaf 67627952005219))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65428660183123) (leaf 67627683438643)) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))))) (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 68727329169461) (leaf 921101138278638931019851006004))) (.fork (.fork (leaf 4227445) (leaf 4325749)) (.fork (leaf 69827109511283) (.fork (leaf 66528440377431) (leaf 66528440377399)))))) (.fork (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (leaf 66528440279095))) (.fork (.fork (leaf 69826975260759) (leaf 69826975162423)) (.fork (leaf 69826975031351) (.fork (leaf 70927023808631) (leaf 66528440393785))))) (.fork (.fork (.fork (leaf 70926621122665) (leaf 66528306077785)) (.fork (leaf 66528306077753) (leaf 66527500640313))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4301323)) (.fork (leaf 69827377979507) (leaf 69827377979499))) (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 137997233135739) (.fork (leaf 137997098901619) (leaf 137997098901611))))) (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 69827243696219) (leaf 69827243696187))) (.fork (.fork (leaf 137997233119347) (leaf 69827243630683)) (.fork (leaf 69827243630651) (.fork (leaf 137997233119339) (leaf 137997233119323)))))) (.fork (.fork (.fork (.fork (leaf 137997233119291) (leaf 70926889492573)) (.fork (leaf 940910596906454227163330347068) (leaf 4243837))) (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728959) (leaf 69826975096895))))) (.fork (.fork (.fork (leaf 69826438225983) (leaf 945862961526514563876414799934)) (.fork (leaf 4235779) (.fork (leaf 4325759) (leaf 70927023841393)))) (.fork (.fork (leaf 70927023841377) (leaf 70927023841345)) (.fork (leaf 70927023808625) (.fork (leaf 70927023808609) (leaf 70927023808577)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (leaf 70926889590897))) (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241))))) (.fork (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (leaf 70926084087873))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219)))))) (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (leaf 960700713901814876047806603268))) (.fork (.fork (leaf 4473221) (leaf 83022322917507)) (.fork (leaf 83022725570691) (.fork (leaf 109411004637315) (leaf 91819355463811))))) (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 965653078595662189055595044870) (.fork (leaf 4407687) (leaf 4473223)))) (.fork (.fork (leaf 84122371432583) (leaf 110510650499207)) (.fork (leaf 110511187370119) (.fork (leaf 84122371432581) (leaf 110510650499205))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110511187435657)) (.fork (leaf 88520954880137) (leaf 119310501748873))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 95117487743109))))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))))) (.fork (.fork (.fork (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062)) (.fork (leaf 4456847) (leaf 88520417943569))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))))) (.fork (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 4506001) (.fork (leaf 4571537) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136283269))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 87421443301511) (leaf 100615985504407)) (.fork (leaf 100615582834823) (leaf 118207768879239))) (.fork (.fork (leaf 118209782161559) (leaf 1005271996146404660473263865878)) (.fork (leaf 101717107744919) (.fork (leaf 4456855) (leaf 4522391))))) (.fork (.fork (.fork (leaf 88520954912905) (leaf 119307817394325)) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 4424089)))))) (.fork (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (leaf 4571545))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4571547) (leaf 88521223397525)) (.fork (leaf 88521223397517) (leaf 121506840682651))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 4489629)) (.fork (leaf 4522397) (.fork (leaf 88521357615255) (leaf 122606352326811))))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 1025081454921766890906921844766)) (.fork (leaf 88521357598865) (leaf 88521223381137))) (.fork (.fork (leaf 1030033819615609698666218127392) (leaf 4424097)) (.fork (leaf 4522401) (.fork (leaf 4571553) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (leaf 99517413499013))) (.fork (.fork (leaf 125906229502117) (leaf 100617059360903)) (.fork (leaf 1044890913106860332580175134758) (.fork (leaf 105015642808487) (leaf 4456871)))))) (.fork (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 1054795642494563965795006758954) (leaf 4506027))) (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805))))) (.fork (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029)))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 131403384741935)) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4489647))))) (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 132503030833297) (leaf 102816619602099))) (.fork (.fork (leaf 133602945179827) (leaf 101717107974323)) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465521065160616904392756)))))) (.fork (.fork (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (leaf 4424117))) (.fork (.fork (leaf 4440501) (leaf 4522421)) (.fork (leaf 100617327796375) (.fork (leaf 135801968418967) (leaf 1084509830141125496230477217846))))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 136905775063223)) (.fork (leaf 101717107974297) (leaf 136901614297269))) (.fork (.fork (leaf 106115288719513) (leaf 136901614297241)) (.fork (leaf 136901614280857) (.fork (leaf 136902151184537) (leaf 138001260109979))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103916399665325) (leaf 139101174472877)) (.fork (leaf 103915996946589) (leaf 139100905971885))) (.fork (.fork (leaf 139100905906333) (leaf 105015911309487)) (.fork (leaf 105015642808479) (.fork (leaf 1104319288916514748262167855166) (leaf 4555199))))) (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))))) (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 114912724066501) (leaf 121510330736837)) (.fork (leaf 4424133) (.fork (leaf 118211393167559) (leaf 127007486189767))))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 118210990497927)) (.fork (leaf 114912858284231) (.fork (leaf 128106595131529) (leaf 1129071441495734758279226654792)))) (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132506789224649) (leaf 136904835801289)) (.fork (leaf 4424137) (leaf 4456905))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4587977) (.fork (leaf 120410416455883) (leaf 129206509478091))))) (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)) (.fork (leaf 4407755) (leaf 4489675))) (.fork (.fork (leaf 4538827) (leaf 4587979)) (.fork (leaf 1138976170883411369896294056012) (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)))))) (.fork (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)) (.fork (leaf 1138976170883411369896697167948) (leaf 131405532717255))) (.fork (.fork (leaf 113813078204559) (leaf 131405532717199)) (.fork (leaf 131405532684431) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350))))) (.fork (.fork (.fork (leaf 132507191877839) (leaf 114912858317001)) (.fork (leaf 132505178595533) (leaf 114912858316945))) (.fork (.fork (leaf 132505178595529) (leaf 114912858284177)) (.fork (leaf 132505178595473) (.fork (leaf 132505178579145) (leaf 114912724066449))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178579089) (leaf 132505178546321)) (.fork (leaf 1153833264669805403740172337234) (leaf 1153833264669796396540917596242))) (.fork (.fork (leaf 4522451) (leaf 4587987)) (.fork (leaf 121510330671189) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629363652716749034913876))))) (.fork (.fork (.fork (leaf 4424149) (leaf 4473301)) (.fork (leaf 4522453) (leaf 4587989))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)) (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 119311441764553) (leaf 136903762043093)))))) (.fork (.fork (.fork (.fork (leaf 119311441764505) (leaf 136903762043081)) (.fork (leaf 119311441666201) (leaf 136903762043033))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 121510733373595))))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 122610245001371)) (.fork (leaf 120410684874907) (.fork (leaf 138003407790235) (leaf 139103053766861)))) (.fork (.fork (leaf 139103053717709) (leaf 139103053717661)) (.fork (leaf 139103053652125) (.fork (leaf 122609976598687) (leaf 1183547452611514839356069363806)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4587999) (leaf 4563499)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 1198399711211152762293703704676))))) (.fork (.fork (.fork (leaf 4440549) (leaf 4555237)) (.fork (leaf 131407277777123) (leaf 135805190037671))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 136904835915977) (.fork (leaf 136905372803301) (leaf 132506789388489)))))) (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 136905372803273)) (.fork (leaf 1208304440340565946931072008296) (leaf 141303956250857))) (.fork (.fork (leaf 4424169) (leaf 138004750229731)) (.fork (leaf 131407411962059) (.fork (leaf 138004481728715) (leaf 129207851638955))))) (.fork (.fork (.fork (leaf 132507057873069) (leaf 130307900154029)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 132507192090831) (.fork (leaf 132507192090799) (leaf 132507192058063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507192058031) (leaf 132507191861423)) (.fork (leaf 131407411798191) (leaf 131407143362735))) (.fork (.fork (leaf 141303419363561) (leaf 141303419363537)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))))) (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))) (.fork (.fork (leaf 4489713) (leaf 4530727)) (.fork (leaf 4588017) (.fork (leaf 138005287166179) (leaf 135805995344083)))))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 139104933028083) (leaf 136905641320661))) (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483601589) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664461525)) (.fork (leaf 139104664330421) (.fork (leaf 141304224751861) (leaf 136905775538391)))) (.fork (.fork (leaf 136905775538359) (leaf 136905775440087)) (.fork (leaf 136905775308983) (.fork (leaf 135805995245751) (leaf 135805189939383)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1242968575345848894931856703606) (leaf 4522487)) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4555257)) (.fork (leaf 4588025) (leaf 139105067229403))) (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555)))))) (.fork (.fork (.fork (.fork (leaf 141304224768245) (leaf 141304224768221)) (.fork (leaf 139105067245789) (leaf 141304224719069))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4489725))))) (.fork (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 141304224686273) (leaf 1267728283084202655529647472768))) (.fork (.fork (leaf 1267728283084220669928156954752) (leaf 1267728283084220674326203465856)) (.fork (leaf 4424193) (.fork (leaf 4489729) (leaf 4555265))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588033) (leaf 1089541)) (.fork (leaf 1105927) (leaf 1122313))) (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (.fork (leaf 1237015) (leaf 1286173))))) (.fork (.fork (.fork (leaf 1302559) (leaf 1318945)) (.fork (leaf 1368103) (leaf 1400875))) (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121)))))) (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1663051))) (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525))))) (.fork (.fork (.fork (leaf 1826911) (leaf 1876069)) (.fork (leaf 1908841) (.fork (leaf 1941613) (leaf 1957999)))) (.fork (.fork (leaf 1974385) (leaf 2007157)) (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 96216998600721)) (.fork (leaf 137998441078801) (leaf 138000454344751))) (.fork (.fork (leaf 138000722780211) (leaf 117110135758901)) (.fork (leaf 138000991215671) (.fork (leaf 138003004481621) (leaf 138003138699351))))) (.fork (.fork (.fork (leaf 9664815120) (leaf 11274616843)) (.fork (leaf 11275427880) (leaf 12214255627))) (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 14362001419) (.fork (leaf 92368640737296) (leaf 11275493416)))))) (.fork (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (.fork (leaf 12080930868) (leaf 12215148598)) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 95668786282536))))) (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616)))) (.fork (.fork (leaf 112161460944936) (leaf 113260972589096)) (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 123156577386536))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131952670539816) (leaf 136350717116456)) (.fork (leaf 138549740404776) (leaf 116559910174766))) (.fork (.fork (leaf 123157382692916) (leaf 13087719478)) (.fork (leaf 113261912113206) (.fork (leaf 123157516910646) (leaf 14228676692))))) (.fork (.fork (.fork (leaf 14362894422) (leaf 117661971955796)) (.fork (leaf 131955623329876) (leaf 136353669906516))) (.fork (.fork (leaf 131956428636256) (leaf 136355548954736)) (.fork (leaf 2482187) (.fork (leaf 2531339) (leaf 2891787)))))) (.fork (.fork (.fork (.fork (leaf 3022859) (leaf 3088523)) (.fork (leaf 3285131) (leaf 3350539))) (.fork (.fork (leaf 3350667) (leaf 3530891)) (.fork (leaf 3580043) (.fork (leaf 4071563) (leaf 4137099))))) (.fork (.fork (.fork (leaf 4169867) (leaf 24764350480)) (.fork (leaf 2482339) (.fork (leaf 2531363) (leaf 2629795)))) (.fork (.fork (leaf 2891811) (leaf 3022883)) (.fork (leaf 3088547) (.fork (leaf 3350691) (leaf 3514531))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3743907) (leaf 3842211))) (.fork (.fork (leaf 4071587) (leaf 4169891)) (.fork (leaf 17516789800) (.fork (leaf 18322096168) (leaf 19127402536))))) (.fork (.fork (.fork (leaf 20201144360) (leaf 20335362088)) (.fork (leaf 20738015272) (leaf 20872233000))) (.fork (.fork (leaf 21543321640) (leaf 22080192552)) (.fork (leaf 22348628008) (.fork (leaf 22482845736) (leaf 22885498920)))))) (.fork (.fork (.fork (.fork (leaf 23019716648) (leaf 23690805288)) (.fork (leaf 24764547112) (leaf 25301418024))) (.fork (.fork (leaf 25569853480) (leaf 25704071208)) (.fork (leaf 26240942120) (.fork (leaf 26912030760) (leaf 27448901672))))) (.fork (.fork (.fork (leaf 27717337128) (leaf 27851554856)) (.fork (leaf 28791078952) (leaf 28925296680))) (.fork (.fork (leaf 29327949864) (leaf 29462167592)) (.fork (leaf 30670127144) (.fork (leaf 30938562600) (leaf 31072780328))))))) (.fork (.fork (.fork (.fork (.fork (leaf 31475433512) (leaf 31609651240)) (.fork (leaf 33354481704) (leaf 33891352616))) (.fork (.fork (leaf 34159788072) (leaf 23690903604)) (.fork (leaf 28925411382) (.fork (leaf 33354596406) (leaf 2482371))))) (.fork (.fork (.fork (leaf 2728003) (leaf 2728131)) (.fork (leaf 2891843) (leaf 2891971))) (.fork (.fork (leaf 3022915) (leaf 3088579)) (.fork (leaf 3350723) (.fork (leaf 3530947) (leaf 3580099)))))) (.fork (.fork (.fork (.fork (leaf 3743939) (leaf 3776707)) (.fork (leaf 4071619) (leaf 4137155))) (.fork (.fork (leaf 4169923) (leaf 24764907604)) (.fork (leaf 25704431700) (.fork (leaf 20335738966) (leaf 33354858582))))) (.fork (.fork (.fork (leaf 21543780448) (leaf 29328408672)) (.fork (leaf 27449491568) (.fork (leaf 31476023408) (leaf 23691460728)))) (.fork (.fork (leaf 46843117578) (leaf 8176315)) (.fork (leaf 46977351692) (.fork (leaf 69532967613) (leaf 8782861)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9077809) (leaf 47380054034)) (.fork (leaf 76915843779) (leaf 9684091))) (.fork (.fork (leaf 9979039) (leaf 10273987)) (.fork (leaf 10568935) (.fork (leaf 48051224604) (leaf 89131147981))))) (.fork (.fork (.fork (leaf 11175217) (leaf 48319692832)) (.fork (leaf 94097810129) (leaf 48453926946))) (.fork (.fork (leaf 96648258259) (leaf 48588161060)) (.fork (leaf 99198706389) (.fork (leaf 12404167) (leaf 48856629288)))))) (.fork (.fork (.fork (.fork (leaf 104165368537) (leaf 48990863402)) (.fork (leaf 106715816667) (leaf 13321783))) (.fork (.fork (leaf 13616731) (leaf 13911679)) (.fork (leaf 14206627) (.fork (leaf 14501575) (leaf 14796523))))) (.fork (.fork (.fork (leaf 15091471) (leaf 50064736314)) (.fork (leaf 126179762923) (.fork (leaf 15697753) (leaf 50333204542)))) (.fork (.fork (leaf 131146425071) (leaf 16304035)) (.fork (leaf 50601672770) (.fork (leaf 136113087219) (leaf 16910317))))))) (.fork (.fork (.fork (.fork (.fork (leaf 50870140998) (leaf 141079749367)) (.fork (leaf 17516599) (leaf 17811547))) (.fork (.fork (leaf 18106495) (leaf 18401443)) (.fork (leaf 18696391) (.fork (leaf 18991339) (leaf 19286287))))) (.fork (.fork (.fork (leaf 19581235) (leaf 19876183)) (.fork (leaf 52212482138) (leaf 165376123659))) (.fork (.fork (leaf 20482465) (leaf 52480950366)) (.fork (leaf 170342785807) (.fork (leaf 21088747) (leaf 21383695)))))) (.fork (.fork (.fork (.fork (leaf 21678643) (leaf 21973591)) (.fork (leaf 22268539) (leaf 53286355050))) (.fork (.fork (leaf 184974304027) (leaf 53420589164)) (.fork (leaf 187524752157) (.fork (leaf 23186155) (leaf 23481103))))) (.fork (.fork (.fork (leaf 53823291506) (leaf 194907628323)) (.fork (leaf 24087385) (.fork (leaf 24382333) (leaf 24677281)))) (.fork (.fork (leaf 24972229) (leaf 25267177)) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [31584645172782617628680,43893531317140859200334999466348554,29856974738307892275596510602104844,29856945013238511299420266272559117,244597423605448176702958263867608043535,26611551472501694385986224773140501,3644649027684030516660369002518,305741587804228498985678562294759821335,769630769176,252573765106094788093570493781053444122,180786690887054981592196098807461842971,2795589178279578608743152335584827031729545696354209435679,43567507215594198805125342282715169,252573765135816230549585931142220648482,42512821916204311943080085215842339,252573765106100831984798803976665862182,65041907921175605201674990179909239969990794612782,3763488851832612090560235606064,4536095224758256227553485590577,32886730854116157514563312765433374896712696565813,329669314529127012267222960764056244278,334986226631124635566015799560618381367,244597423605431251298329449129104019512,233962301564954213651349218352329396281,145239412794,233962301564917945434038904101108486204,204715716399240931661029344854877540414,141474762815,43567269502090665129625028923592769,244597423595527730689204753130610757699,180786691055414826934773596026428461124,180786691055417244786286724495748370502,233962301555033768375663631139632320584,3169205089899514502266808701009,334986226631124635566015735788138664049,271180037251692689122361962511932854386,670534036277928139634495724048059182688389363659444363,110339657869,3644650234838908657026756776078,36602663981582066421923,20852783340496355792454561492275485,3644650234838908665822849798481,233962301564954213651349202958898172298,252573765135816230549585931148931764655,337644682622678749505226878858565652946,8377999082246483840703722178747220211381861558911203314847680752517623539467662914491834788057586,81852120873566782237055882237085579167850723316216,31364555244625819836389309463754911226474532470828342600196877735352996351]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 114725257962762544110281961120876086529582506614997313936689159278708113467631862487272156049783999853031642474772135078876684841898081491580388265834903919950571967529472849961238149161530099058450017620067586303823200307253478409726316660821457081079928254841008661354380250355430973700992767772061032893071118857464568945704722246121244543753207678078469180801308317099550207566427366695039768259439238642697433821276699828883870951451451063964358231529376153087840009907026243046110742231968190672056648163432628588179252868242143084107422631672119159859647396249003490317832175277326089082381656094289496794625879223302769527074339158231426094492816511538699569815543948910786950160510478800517990508734599513067688424480054759607976472908117431364592381292918236658255312169483554560209337838800837101969436467729836552247240715360236158585763882687657320276556735337822571981989788504562487424244242805291222328040190241517841221923628342426765532412310055875762517849157993500657540952208070752602172844259465931162897925698451205502194576535868210312141666865813271975897502586601599643316799502222609038230123482100028947618268678345876559489475507440890948081747051390251932516855244207007059395163362682622128048155540782659118767832274929747898255650109115245384957966469239431042065074888400602649287940177158886998848162052553460886041344328449352802683708793468972851491681678450719366282231004622812526593258027350727075251720375323943991655788465100062243957446775283755180295653198725953394380774546838960118103387793863652079676553072119337973294882050385357386641692672401548701499837740676584258989688577662929595453559490114898624986307157691189748307026276650693747269952792526990817510518340841245602057549743007598049353714279181467492018603508654664449995820683466699315235901556076910069102210177964150373211809277129533432604833022908081048040077135971360656209550889328254322656607290716806101985853611690627086019938407660918698433050784658655664295772275868141295192864903112168873000098518381453589016847240430349481076772657717233087674479421776881747118177040240463553752942595457746190498148691776621740070434494711287725729244936344337125227769412451282873705650357920022623211035420221536368774937577923712231295674960486975856963924286658804600858888036678065427483234477793814084031627047642750757883655225937946368284225099102944302024722924394554861743655538927968242932370621845051583131660757057275854310308210898801525109268932853918255801088301601997292182293966496371711491818470744467832095319680806722066980092807793630675502497637588736482250138737349005466425598144197549147360301943819460053216704435017120123599374326285113691072060679609652537015293168318104092952927914813631102852466629491394442633526259028870049024277379103047220757915125766046270173934007951845466279034427817239665930632948298669557945180857583463388940791490702749239747626330714342155731377031554574869215230840104418525713403902)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [271179793743935201530920368754601497099,1022704966094541484460903586272854029709666960195485983463034687140376458358852123757121737277,233962301564954217193286210091148644928,42269670743487100654289191162679874,29856974738307892383682901658997315,146314007110,29856826167367962444069992996016712,140938744394,3347527697054309484932488565323,146311647822,142013272655,3644632100508856551023087981138,142011241043,30506011840789780518678424959226454,3288099320137791868688260272727,3288099321908733349556975440472,3268289863133344097525284803161,26854801702185222375792807223038555,233962301564917945434128989302559871580,249914984615784383621548223609961157214,249914984615784381850534671952799076960,233962301564951795799709967101868380772,233962301564954213651349200758264304229,2206991148294064896001969964121238533673771585601999573610,39674790119581311752153971198857836,3169281252668872079474821173870,25962752021863400093065534578922097,25962752094399687139706233443357298,265862232723678548598829126245079847541,3169205088866370713557492830841,26936109646286007343011323707789949,43162096766047774152942870219264638,271180036964453118732863071963556090495,24989711368122979023220606944547457,751328401830199965595201289394025873053751355124290178,244597423605431251298635693903765213827,220668398865760987745790957904384791173,43242750948432238402841872903017095,180786690857339584946068513693184037512,29858083935000943687662457752916621,271179793743935201531046476141237637775,30830530399284353119650688324735632,3723878398533908730527130325657,265862476172014914599720371986606068378,29856945013239396743135804331037339,22068687928586473165191941049422492,212690516010896621932307325074059301538,25962722349988821341376621411570341,244597423605431250413191978365706736298,1644360053834124907879560590187592115753643,265862395022569459364472591800288678572,265862232723678548598829143839681811118,32454242362093741088905258800255665,2341300877963929563555027474510490168103602,289791500535351403257753963260164870838,25962752089568706389893164498195128,724429103592760930810884941663036444392022799853818554,271179956122054270383555546618413191867,4912455596463784758257670165181,2911758289621937579575088452286,233962301564954213651421275946368668352,25962682735907564155164629111149250,2221506200552036980309000792616955120718533,652578758135506789800385801693572528914920876331504327,180786691213871151963536491380830638792,289791500822561956476607493682885169865,2341300881777161219535163002771723456516810,149533594315,311059879228909325849004238567654429388,25962752089563983807211123655054032,122047429718497046194311240301905140033911867413205,3961659608259324773984574608088,42594189297145527381072347183256282,244591987919657472650655796081387279067,2504646385162247045344412018594736892187358,4912455596463820795857493037791,1916619174338915858696245878534242788872931,29856974723800339286011030179058404,244588337076025290608459886472533021413,212692057454238801643915383324452229863,370205737639938783449907585827650933480,329669314529127012267078770800868201193,44542568424457712653901311507501803,1644360053834124851059899494347431228150508,233962301555043439782256570370831586030,23447356888771741744569669006988017,1807715528375983369304425462184607456072437,334986226591504507170974256626002563830,3410846323653959661689171095856844821990675454692523277079585299370745,30830976061325863755319076650914558,999813279286761791826310117152228161210990778504024833,2693952182760441666778899550980,3268289863133308068728265839365,40242687689799242288995239051301640,200727545010068633427437175704557556491,364888825656799119958292357586529555213,24502874186638529578146048844829456,30830530399284353119650679734309650,2911758290802529200292499755795,233962301564954213651421278145123488533,2373977959347879584934389398718513078211352,233962302485982816232872466982086415129,1916619174420104918231852760711298420085530,29856974723799453788243500499112731,2674044785497858175912212894492,904031575804392245143645056591249485087655456158094110,253903155380969617994779963607809233695,233962301564917944991317048545599984417,265862475864968302991017218532130722595,24502874146735860711267074377716516,281147461922349419965352512788867846951,22392612138036380899976930207601448,83315049932860162167223783618501701122302156215084,277161725224587245070889657044823184173,380176407275923842260080016913644009504578146004177712,25962752089563983933327306921513778,616660893361244634917876959081563503935457337356522294,1807715528375983369304425462182401990366008,253903155380969617994779963608614540089,30506011848043778158188776342065980,206045106109543777467506061348937241406,32453915510862602248077773164024640,25962752096817538833002882751959875,297460470600,455856722766,484851290959,583647597396,612642165589,631971877718,651301589847,720029455194,42837340469862738669863241236419428,43486615319706200879726026239841127,364226158948499234746089019493185753964,366884614940069066491896633613746443117,45110475893359959425771834543510386,45434994447018386152554990564086643,6225499801588596,50986810552303883125,37870727538269164406,49653582334344369015,41944676733798531495709248820712312,41944914447302065171209562179834745,139867362170,139865789307,42269195287456958222492404841288572,42269433000960491897992718200411005,145238627199,359571913673659456466677129345408177024,362230369665229288212484743465968866178,152889137202164522095492,45041333361668068229,47023079926505870214,140937696135,140937761672,140938285961,42593713841115384949275560861864842,142012289931,142013076364,42918232394773811676058716882441101,42918707850803954107855503203832718,143087670159,143085048720,143084983185,143086818195,143086949268,143087014805,43242988661935772078342186262139798,144158790551,144159511449,144160101274,144160363419,147384472476,147386438557,147386045342,148457952161,148459787170,367547281648368951704099971707090244515,44867086978116139380684467528078244,44867007691916920606535985130705829,149531956134,370207684929531356174156151264447304615,150605697960,150605435817,150605960106,372864193631508615195715199948211622827,372866140921101187919963765385007993772,174452390298391180546989,23925801871817446318,27276968179891573679,36537499319772713904,111665861431691405122957699513307009969,43568160889042846643447563874079666,42513495399111735134625541478880179,43243662144843195269887642525176756,44542112777886345611356556604085173,43893095480028267547037878207058870,44542132587345121000604190248211383,131607203006126057341880513773078516664,44461220852975272587126889360790457,44785739406633699313910045381366714,146230333572347556178044010528775214011,147559723827409301559495147541484213180,19148456740462739700920832449975229,156864157617870763630015519223218181054,45110495702818734796936891365200831,44218069680258061298283212308616128,25259109255151096769,25943819126769259458,1965936960294377591632303044,33871042882779812805,35204271101276263366,25963197756440607443559670334100423,40242836246231619887554211526120392,32940752769726863780025591804466121,26936753373896771997326899487871946,37159692081219635016118158491751371,2537306182768594304689039410043194709382092,2537306182768594302271187770813936359969741,3644646608061341711345616720846,29857420399139886651724736125899727,4555910727129671834804542804944,3169281252668908119266956415953,3169281252668872081673844429778,2614616411533125862831633339347,2852329912262680086762054226900,4417277155666058993048671425493,30830500683885788332523516058833878,30830500677841897104213320446415831,3723878398533908730527935632344,3723878398533872701730916668377,3723878398533908756916214698970,5070913132336810622118589895643,5070913132336882679712627823580,5070913132336882697304813867997,3723869935610413541557664486366,3763492480381300689683561190367,3723878398533908756920510714848,2614577723545570838075144279009,3644650234838872628229737812962,2674044787859293618926168249315,4516285764802221305012859180004,4516285765982939033117443494885,4516285765982939033116906623974,4912455596463784758257938600935,29856974740725743914825768683082728,3307908780684068547398021354473,3307889435804919377075756274666,3307908778618033211142551573483,3307908780684086572792720856044,4991683760158784831759117456365,4991683760158820860556136420334,3723878398533908756920509666287,3248480404358026903089242706928,3248480404358026903088705836017,2753243933792595895187973280754,216680227991626146631373964474400740339,5031297842006212819711761978356,4991675297235325671585865274357,4991683760158820886944415486966,4991683760158820886948711502839,3565412399737351657696087249912,4516285765982812925730270483449,4516285765982939033117445460986,4516266421989107470946063881211,215350837716757361801984392577199215612,3288099321908733349558586053629,3288099321908679299764377228286,4555885338949590164649665762303]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 503331060019387794159286310686025486783152341393254321017446512853282647437204875024438355388421196946534369625005185214556257184251595709208338646322012252027810410516197582889488706302317742124415930477835484881119439473757870066625278717751783872373920240813779004752462146310219409093583768444259606842887072424635754488552529461028213756985469964726153196317899747014926687057103169909310820219622150237049494557222075126375779101192566019320947569933257044396342705108873985756480282588813771522791058410769360169045983206311978055103963587951722106187735840318540197629869076608643090608134671036516663632463633954557130168443500644736320936537193935257181838523162266626311789309045412467898325459872742927866681758495411138322443092565275960988763251172246999022027795654801831217758791678210348188760230018994300233282591758731336643730365572183238899976987893479013744640791395684152056611018446450416184053692127394628818963774076672649413840893980746394195012227540099559161864760786325379949201117065425372306165144829267417246673682621759129030755865486532086934151865676554124929596642489818963764333407567710241093383530817995260751409908883930328946717237744127884100475183756788798846352329338973295766237261135584911479408245663906339933313053920447002783113766282875560651164149108283566176270193094359977833100436422330396735908011875653556340015423907518359006509886389689111038391730283146632672042955795501248027234764524949139419269146899201136959557756334580577480431936910892837019813119021478436232167336229347032559168805635430788255786989205769910274644488642473558961470316268918962944593719877742003883349273466999376891528209197794323445269578814326111151588618441055651151852410852600702822058208071445137140172477737466113730726631825418324716522251477654087906952812405927547341702830197955247959253974223167918021014892881637191079202084385289196078567041398357893580183210871610028365931106457068249203316831810147368443341002194570616062063123965173951071705393467795382547194756135157696901343256681950525847664751772025289725667951804311757866789614400364159347853908899210087796200341403668973421494459766855273597121161206528931636086047121918096525665878641515884283237683828130149361183638334179086488905731290834127830471752964460744519507846078314884920487501987071967614346989889160701257306736348195113704297676713669982926274751738889862845799055780798818625233331748114172765191945333097642271005037183960855185849299767045423618663086783561498242054720294215261248808873931827342551004619898036736228863378215260709554029078024645081589358982799136175925168795618489354737619747613768899619916305239152335252480518846601089377581166031758667624756752491704094300134515911865541416934907544006464234938388530073903057712548746935634829215391569711756596135482494153346108845310270363206978317203669325115537348262599575775208144089371335632113825399987625075792882002843152066961061169712173507927827822220879909585333806844172927230842227113236748423106074784859001896749982995678537419994605888369694473670955905400668650596915751453339995506966091625563453793630664291517126163804280246930955295971654671295043456530481187407450310069140812146151427273850780471334831456161702705492666878783893850144136094471356785186066683769706027673958028084889754023320091452563760883585046348760121906907148018436942642801926163709699752906146221297368485954846327062647833202344602206840422436196931554733019831535062227665045302261780898528339401078043683783106870065822232930922403109049549398783732009798747367765794961878659451528145316171571658290449660596384945557266348383207513282838420609509463516960794901917823234464329514152572709232911774053325583791230196922209056567283498747782050970915303145636751549808432234891834787173894091015128328292575561051205580592964104554154676198097707690790226482322362832137310858630755571507845393735092016930797572430464150211952968209462519753315304530750671730620414482376703205969779407144692856198315630027060325279691919152602664639772224645889364083598103730765984993122994697573413691530577850939810773835013799930122505192085961066912959448321439548115501679396833)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4555904681762703998716461061120,4555904683533645479585176228865,4575714142308998702819847902210,4912455596463820795851050587140,4912437462133768681051288769541,4120135278462438794664872514566,4971874301383395579727426819079,4734189810446059357424277459976,4833217761362263787724288037897,3684259480983130226464554357770,3090043417567351111140193866763,3169281252668908119269104423948,3644650234838908665829292250126,3307908780684086572791647114255,3307908780684086572792722691088,4555904683533591429792578016273,4555904683533645479586786841618,3248480404358026903089244673044,3248461060364195340917863093269,3248480404357900795702069695510,28559851264043388645279596993844248,29856826167367962444069992995918873,3723878398533854687332139701274,28559851265248772635984480359683099,3644649025913053013600563106844,26936159182022499016046890506032157,29856974723800339592255804840252446,29856974723799454148540266781774879,3169272794910591342927906903072,29856974740725743464459209144701985,305742966938750860027394045238614332450,25962722369331634563314672255538211,40242836246231324739633639013782564,220668399459958907385740074008964404261,41216391921713714539212265485669414,220665883688486002845391156707193164839,29858083935000943687647064321692712,40891873368057206489992163032306729,30506001937269170889557269914817579,233962301555043439782256570371100021805,28559851265248772581947881634042926,83315719020552326620120807292647205998004268176431,40891873363220765035519318435796016,30506011848043777960030395153749043,26611551472501989533895802172478516,999812544253998590460794385441513639343217746919920693,35374939035030261663501614721930295,233962301564954213651403246153889748025,29856964820279139505146324918506555,28559851372847745428279746837877822,265862394982955378107340423002442961983,28559851377683448706738262461387841,285803330275256584802972368094839116868,29856974740727514964384231824331850,252563705030931376126233574522846286924,27098557114181036642074973939635277,265862395022569459364706811967606887504,29856974723800339718400574065513554,30506011840787713996911619969029203,30506011840787714159041206554367060,37321812696675042520708286523020376,36997244631460116396829827500610649,37321812696675042628810070742701147,372203474579307724337596985681841820765,5531221893601067047596593882825090231511880799,29856974733472188510733840984478819,212690516020836410021178806148493481060,353584951541336113086410922290035364966,30506011848043777960030392469329000,24442994367444064169757751962836030959159350377,25962752094407951443202838046872682,233962301564954213651421258353375974508,3961659608259324773984574411885,2989173914187913686821388671346466608125038,2983763960870201240130295964806236683375728,84046469741204491001260890444789274083860124275826,3054508128636733871806356595973366104724596,233962301564954217193286221088143971446,253903155390880393487528392235268412535,25962752094399687139712835882325113,4991675296939961558431434511482,26773880095735248403402004212552827,30830530399283615249887734573470844,233962301564917944105729211220783797376,233962301564917945138872997732151694466,25962752096817538851017283140588675,212686865177187307444816908431369081988,26936109651121710621469840138179718,8141604095638547892120304075643675190909192072249525736588,3211666673355196804509224523548354820213675150,2068999877609126981555367684919829447742607,28559851265248772599960081387230353,3288206923538307164594506208402,3644777174263631538332431291539,265862475865002155865607695309296112790,348265037206907844846912664000298030233,174443973988401363246565036099699655027577094983116954663274222746,4516285765982921018718397142172,3288099320875715681430851163293,43486476661956663344217073532376222,233962301564917944991317059540984763552,41216391921715633288841700593538210,37159860451945310204367207345001637,40891804032533788688449568587388070,233962301564954213651331188558778078375,36997581374121130480728698708563112,32453905642403350847595833979311277,253903155390880391863926667978708063406,372203474559489802933572223882201470128,3468626263211157356941418909042988732109234401895767599334449345732491846603773110,4991680133381362016668612302008,4728248039213607473803321072649480717419746489,265862476172013705378482625205320029370,37322139518890485843187749662102717,751327671079381300143742187551609514912241527158019262,1481023850745019875295676635358312045745343,29856974740725743986881163159966914,253903155390880392306648525745857991876,269408099156990343750078204944663368059641247310124230,4575714142308980684023291909320,233962301564954213651421275947709502665,41216391921715633288755936536466634,265862395022569459364706778965074810060,37321971167507623768772758745552077,285803329839493228493781202322612229326,48615614190648504690371887937296483484846057876336675017462991,24487345372134613332533309217520347473809511632,212690516020829156466243086382749717713,30506011840789780032247875438810323,233962301564946960096377471987784619220,233962301564917944548577176378059789525,5934523216631852867493776841628805816339750472328393528535,4555925234239507208155616023769,4516285765835455165716335203547,212690516020836418285482280756957943005,29856974723799896564157659196331231,337644682622688423272516633379289797860,4912455596463820727671933408488,200727545010072261828227523482348885226,233962301564917945138872986736766784747,348928272010818129802198241841128772845,4991683760158784796566153303278,30830530399283615249898732911465712,30830530399283615051696364278158577,40242836246231324307301269463536882,40891843652659379770786331343197427,40242806545342526317200218160272629,40891804034950016725963358953182454,40242806545342526317202417183528184,40891804032532165086738498650346745,3723877189607836898926196954363,3248480404358008888690196354301,88431287059663199562113333663126607758584455468286,5345964100589470054162773361620868134519309410677877380353,44866938387828230500183356050052354,19148842992262549350840910433326340,271182714529760371142857923549102609670,446096283949101959950210313,271182714529760371142984030935738750219,81853815860908185787200928598771494823834271618316,24487274584762717512368331901131384099775452431,52093929536524157818131,244591987919657471765212080543328802068,138253991962742876746046859520825103638,2989169259780498408833841709146383762855192,2337505251030925999026462627099,233962301257902770029004739477327877405,43793819129007176623286727447342272061158439258219925139100958,265862476172049973448723401007897777439,40891873363221060147329729265702177,271182714559505990934475874395163989283,289791500535351403848500148974770361637,4282233123276535247531950838859133605558687014,40891873363220765035455546491966759,236968727547448260767086522290024252662352056466834517009813837100,28559851264039846780347651235779886,233962301555014424824607943539160552755,289791500574969112473386972039515608372,289791500574969112473386983034631886133,446104400660633770826765622,289791500535351403996074101564446774584,9024387452232821558911250618473614195940164889310489744701,2983740694511902496471218740731690876147011,79197345092,29856974740725743914823576639247686,180791640716103037802978328794078909768,26611551483382321910427464744834377,233962301564917944400877120798183134538,28559851264043978941085557385893197,40242836255903469112283620210808143,337644682622696886934710375181049501008,29857420391886331842123347839522132,285803329829580036330057194135986017622,40242836260739172444772137492321623,3054508128636733871807537187594083516028249,29856905399158139304706844298581339,25962752096817538851017280993006941,212686865177196978851373818865549481310,3644650234838908665820970751328,25962752096817538850997489246410082,40242687689799242252957645939316068,30506011840789780536655439535543653,29856945013238510993142506262533478,3723877189608053087101741962600,329669314529129430118826156826532681067,271180037271499730046202059479529035118,41965017434389698994899431035885241410077246356048445281603365106438444401,291120891097433160043116065561255810418,30830530399283615249872344632399219,1287202962679106736687261877917840783126101621098419576,3763488853013491957046961411449,37322139546697403061859105378801019,244591987919657472651088141645614847356,16415090826825700055800632573809323406120719741,3644650234838872628229469377923,252563705030939839788697532302248220037,353584951561122601090581810463697343879,25962752089563983933305310782461320,37321961263987309521768161523144075,309729758638744421663963350929434219916,29856974740725743986867969826723213,350936555684355638941192705867319154063,25962742176372263093350481607529872,27098557110553226165562959485932945,4991680133381109777697224824212,26936099727048771907200412662764950,41216391921714895004714603023603095,180789044280397931634582743388680099225,29856964829951874786153388748281242,25962742176372263093370273354126747,22124680539817591831485038769703506774580434332,25962752079892577412450068075025821,25962752096817538760938691644265887,4555904683533627465186666747297,36997412994933269685059215350306210,1377018815095212671564847581162046186099149934054970787,212690516010925636152086164764332397988,37322020685109933053746711951349160,3307908780684068547398826661290,40891873368057206742191543141799340,25962742176372263003291684005385646,244588337076025294150126596262206150063,50825570876210326875584870953552452867244914655229756619101616,37322139518890338269224164869576115,212686864563100137711684613937781183924,180786690570106061398862620982075692469,180786691055417244786286724494137726390,233962301564917944991317048532981880248,220660610242190476886619678899851105721,4912455596463262281318677255610,4328041500788779237982774498749,521071823092159946442413505,162184233775764140360870569237741704643,25962752021862366931282220647486917,30506011840789780320504644432991686,29856964820279730161315023364265416,233962301555033768375573541551139198409,29856964820279139865504664390112714,29856964820280025435358374872520139,40891873363220765539929073771058636,253903155390880393044860584262595712462,271180037271499730046202059476307809744,233962301564954213651421278132237014482,29857420400348812579478538015905235,233962301564954213651421278145392121300,22068687851210498055109441380160982,233962301555048275485498989095393695191,40891804034951787901631408023180760,40891873363218994166102640828257753,233962301564954213651187057966533350874,40891873363218994166107038874834395,285803330275256584802972368088396666332,233962301564954213651331188547771995613,40891804034951640327678826399929822,26449272401929003310474641363015135,4912455596463820795849171539425,271179956122054274515806374113321948643,30994037522091017587401644041541093,78198991277354256775661154891787242621607850808806,233962301555033768375663628940072195559,75275987959136307973373666739483875052494735545832,233962301555043439782094429789128496618,253903155390880393487528398838243988972,271179793743935201530920368754333062637,312387322095349342206317943922765796846,233962301564954213651349202946281674224,13732644744760477662857886165045544297675492750495447062002,40242836246230734389795478748698099,233962301564954217193286192484198159860,904040344814216246511890287541567807235314452946589173,75276211075482638865110193350010918083537493300727,40891873368057206489992154441356792,3169272790188170816862733473274,289792230989302851790598324310127547899,233962301564917944991317063940371912189,40242687687381390667784777257948670,271179956122054274515680266722927711743]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 3557727708711852453721035510792436513083523816517176512968782788986302211280909115069216055068217100568140744806220017717393411790053652003081802927041012319787094059077539900954626781345897980820904560550291630350100028365829251520753070545808316649452471374999920956925318580516074292877995101391398355734115233243638693689834169580262177863162884876342492026875843882079669248544995368104566697857738864851261458946755933347718949819816500697245561438538070377278007812462267764452975128596065460186494110750199540269145715564238790258233405460410324136127167229382462682319977562255655672748681794293741728549470027444299075310957443196833983297607938989139381366011225100314279249829400296932004026061318763325070973631973030944467243028869085862993883284518778633291382500799783776051179587208791290991417724158344790434232624960881042402916696656240441462665490910117984969780680593959402197479773225842070932339087696940923765612258108814397099417544007390192907740622260023169174821717925489094123119633815071321951209321390241259705773231316581053924855327130282010859665482144238407513767598156320184485212536009842805556641883661649966569222585694802659983714633766536338217096342238957079113943455974153800929186173192454215581134112919956133380001562755418947203511946977893832209806702808398113913652450842591485343244779988461184608076637931616840019700643685135571325860282773368498007436408947379119386624697793889336215972803717478441143849454779995778883867281524435661711946997487295827286615360321941772513655965773773746708522581612077408915455245826968326478753296294878154555650329406072702286098628710602565818759443803172679343313908214484626370769844586330395712341145232446308620303011724304992805412400717653086082571934902694786791707123562003791868649488311804590254501017884821360791235549054236197396477955737452006622655110554746455369203869695812899182400447381156054261988352439639892432267823402591496714727056050177471240554301588394875649810172272522521474101737235659428263146119969783098404566086497337789521066998972753823680425316749089528201184174551025195820502712816275140278512376731755935608813802392700905932269418512955495250088699981586831290581737492131020001455301178233541902793033728178598869074360726242106147404730011544975058886567739586983132570378625062506821932285905077832984507864653862157207683947590556844110501119619045992456771010783054800375013790534244757187052322557578493392005727515002316575018682636842751709189370840277773294083172624853599361098130089671583179540242255880274586083843016405741473315715657041726165027580726360634563622043743931668856314294566219002837130916963239633097470014873748923959678448009094752680396928106469277761554179809467116793579521661285597948228128460051582161138930124707414609466740116661246406468138930701400664676823566608155459696107608068979628348213500082555036814347398847118441022709666715066541124941034941754331450287717862234637412225301533031044901250133885656259318330980416808339394906479263972688045412012795781789799432279958939813517586539633073376787364707271563919917709170391548358557371496029424552841166657704240208884340476964295832756998998082559850649189804740454390158223377301441384013166047891612647243888864168170014292701962142516819415622243742355920945689418600853806217172234430808886382732001920703881350931920638264090035000236788998579643746148018830579556045044800596507688516446992602991742234901954746095274488218052209759840135421873134003623502215521005239485454556783736617274708897101176438264055178710346111086735771417717313764245930443355166916640113134946329827812599585524686861726445149385924996687311574029249634913298826044534149654658237606179986173335793718063864662129006550848020989442961046719587423586497604368327416868985451702973908478464929790803580310198807812477010348683868304782500237759343714487638693247952773650711246667410108007675653426663685186789537974647893883065336155554843057811511395700809920476391541599634252895959787773779850611126245567267031255632559606071693869384897858666259519075144339412338066942777055401740601613389694028967478868513229988930296228833233971104060605219857141652213869306857259158)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3169243775968373949579543352836,271180036964461581656322212317681587717,3644646608061341673967591003654,351586728002387961548005855961689462280,30506011840787713996911622384948746,40891873368057206652088755677861387,265862394982954168886372903193915430417,4912451970867007538901256017428,30830530399281401352353118770599446,265865153450081387399248813215248291353,4912447133983083493446827644443,271182714549567412066698020513477563933,34888101777375073651259213396514334,2341300877396022094652780702639967132096031,2943916169519694873247561717574021342166095393,265862475835275876673440246468148991524,33103021987555305858152680596968999,271179956003212031039557772898600752680,3169280052597579674625787074094,212690516010925636151978058582066206255,28559851227771334232054041977853488,40891804032532165068693313815287350,16415090826825700055800632573953440793757128249,28559851265248772599962280142050875,3248491284690277327364642051648,44785739436860976929011275919660610,180786691055414826935007816193742739011,29856974740725743986883362989512261,36997581374121425610610668426499654,26936109651121710621469832621758025,22068687892318255800852101250422348,271180037271499726651875011740520158798,4536115777825355249546074101328,27422946905149826026989546490664530,37159692092101738334143883918808659,21905774902143333542426947486848596,21905774882800077508576728058009173,23853123972658047144816119916893782,23853123972656866553195402505590359,3288105366537777359709937374810,3169277632975053047279622985307,26936753379942138965160789619938909,3644649025912980896623501022814,25963197755239945819331059543709280,3169277634155644652601455580769,3169280050826692261144004302435,25963197755239945819309065552828004,3644649025913052998207131883109,3723877189608053087104158897766,3723877189607836879129082041959,30994037522091017821621812698257000,5437272044353652465894066198121,5506652307472990087516710377067,5318301638800411886760642352748,5189558292861519477007419119214,5278689975690066856800156063343,5397713584015876623325587445362,28559851265248772473837299709253236,28559851265248772599960081120138870,3248480405686318590380841637495,29856905399158139304706844298483320,28559851265248772509870494774728313,29856964829951874786153388479780477,24502874146737336648951355551454846,29856974740725743986867969558222463,28559851264042208053658877703493248,29856964820279730161315023095764610,13630452741397639578954853943252611,18012661600025549506774310002628229,17850382516155707541265138004006534,2003795266946496588842850655980383863051911,22068687872975737888951016173573768,2003795266946496588841817638312256127669897,724429103592755476988986430831458377816360688599438986,652583508372738043721041670119734879702050942634694283,993848156205877428237179536917616913653569662451259022,32886730854124797821054468377034102546341315057295,112691631079557781695322260918673149661403998716747666332063376,122047519106602082881585457265569086092315010897553,1676260544721728074391595157167801099542558120644515474,593311274644,528325378009847721490650773,26773830569670458128924066040616598,26773830569670458164952863059580567,44866938387828230500183354170775192,3169280052007283877461758482074,3169281252668782003083959244443,4728297049179121278206568344148675895746467484,41965017434389698994899431035885241410077246356043609283158967218520299165,37159692092102476203906832300873374,212690516010896621932307325074059073183,233962301564937288689874613543615076001,25962752096817538832985289760183971,29856964820279139541230102888486570,3644649025912530536666133599916,26773880087272767395863820668868269,233962301564937288689856594746522212015,28559851264042208053654481267594930,29856905399157844589200000361731767,305890850043459838516926137,26611551490636024402067829469484730,233962301564951795799818077685403883195,108680366977077938530176828629935572797459561751736966823810752,1481023850745346749501718801246537436632774,30506011848043777960028198278010567,3723878398533908756912188167881,2765985240045113053244734040914617091495627,36997412993723163165631924591138508,252696047134381388898506445,289786876145961771415217476801295685326,257530865491592501848708815,1644360053834293267727412465343777556862675,233962301564946960096413498585780328150,233962301564946960096377469788761364183,209168961829763779417872088,40891873368057206489985558176896729,40242806545342526425350395924059866,257530274673287620554135259,218001829662727834747757170540064904924,2177945404801116451703865372547618703939293,187094868518552987273911242206696292330625631655646,252696047728907117246289631,291381969212566821246605024,305890849232787716334425825,291386100670749782863779554,305893210506125332960253667,291381968509954701841929956,291381969104480430189713125,252695161690665850840028902,264785305961082206012315369,284128119074916272807614186,209168961757688593193899755,286549216800670548753651439,286550102244386086812129008,243023164837912070457661169,276873678605426568644007666,276875449492857644760962803,17841690623902616971830258933687263543163361012,17841690623902616971830260114441013847160002293,2177967334304589679117569692366547475502838,2700641055169211538070950495461692969064184,1807694924936400511034919268793056987715322,2177944737590970139652135434716512873879291,303082807244587407094082871253550765824,2177944737590970139649920672374212061599489,2177944737590970139652135434584561814083331,329669314529129421411260260526320785156,2700641055169211530817395577773917920827141,2177944737590970139651102416916434079192838,156867321990708179420038146287872513799,12132547401258887863985200816477437477809035016,20874875131029300816727669408241381622251001612,22123733193708570964241803675657966236931987213,307070978079090029669187969155220117262,329669314529091945006090234771340007183,15700944303434140832642411335209231974426220307,2989173913133277912287808697783090089826068,303082807254476418969770419076002486037,2482854357028789678538259382751457065572118,337644682622688423272246417401647568663,180786691213895330036846605238414874393,1481004571746467187767210688394810408146714,2989181887446478166529895857524152680584987,2700641054682186082098605347225885021050652,30830500683885788332490530710001437,26936278024267008336379222115620638,212690516010925636151815924593944467231,30830500683885788332508126117271330,3169272794910591327533938546468,233962301564946962457776897199837288229,66696020751470984332238641286424865389959195665997090630244134,271179956122074826550266030353585805096,271179956122054274811332581657615800105,329668097554835392978500526735466338091,30830530399284353119635293014464300,40242687687381390649757184340432686,2700651024622568802706674099068168559662896,29856974723800044570458016686970674,94768633651,233962301564954213651421284744609404724,2482854356947600610534416054848631715665718,2069001871613459173593639282693170227156791,26611551483382469574447648922146616,40891873363218994112033057020745529,25962722369331634455210688206870330,2482865656764828056489534880175064268150588,2482854357028730248949022430293048989849406,12359349148265372008060918864127908967869342491816001705794,33103358707245695955364507380619075,4991683760158784831759117424453,3169280052597579674625787303751,138253991913213185178547718289151760201,11062487347334487942603347811156493484757686090,233962301535236399153582381987590575947,6204293315465299296989838698373209000649394798991710099276,146231956501879062688350876400595769165,19148654842304490836573140475451214,19148773691801817150767305839613775,19148773684548262233079530791376720,19148773691802702594482843898091345,1377604600954465600630527540450673212790610,19554352551975701459364514024920915,146231956442449478321915320801214863188,20527908211742055820099352911943509,168164624139949414139468638927088523094,423416289024653972068382953145839615246465985926274937807483909937668774172503,168165110917787155334476501436167624536,156202140085361327085023933682649667417,19148773690592891331152676664907610,1370952487040207941797264964041226583165344316340311899,160189824122226422720232889079523710812,168164624130039849196087534577138276189,156866754083246531466558134044578813790,156866754083206634257657282712816588640,16458891953818143569227199245614054489710499687,446097317110909466358945641,19472777164470430866811251556882283,146231956501856093097778198446276351853,2765985240044825851154586815022712759785326,2373971310124390039708249346681830655825776,291120647708510662520489239448689252210,2373971310124390039708249346692825772103539,291120647708517916223070978194240378740,1904777181797435785762322449001416464790312885310221019961575664445135528855345017,1236051788613281025913432556341024137680763,2297891170954439507351533885310,19148773690588758755936268092446591,2989173914187913686822569262967184019429251,307070978079090025240311910661739747205,299838397724321049574905734,19473153547808627752817765716105096,299849024616298723656603529,94419037111394920363447418827008681787395070612271622662657930,271179956003212031039557772901821978507,8386791446458905664085194365116777850200191041177756211086,36997254528935653899748888864331663,24442814656483242448361811691108135057856141201,2983763960869458464017171374538040177596306,2482854357028730248949022736542221697554325,20874875112419865367957181079844250831688046487,289791500822561956476607513468725761944,285803573664171828623017455461854549913,22068687843956943137421666868926363,1643315738047225945516127020107264722166364110404720540,204715715834702797636837746145348458397,146230333701102992113164492121442621342,5486560503535783591158812091441884316251035551,13757044938430032089155935200071509455100073119804841793440,16415090826825700055770409428463068463292258215,48615614190648504690301097239409630498564445026109567309977512,20874826114417728252169940207452226724264417193,16795825980666007460446130591242158,2341300877963998888197227455792690379528111,370207522650437814187655836135850776496,253903155390880393044392170315171993523,30506011848043778176200983613020085,285800165773683075890510620397005117367,160191122384607943726809559158115473337,253903155390880393487114028083395925946,33183943597635009038699129747019708,110287305069234356992006667854443468588442846366262856084887486,271179956003210821818590253090073221055,33103031854804450847416890883315648,2248360270018290800717692245955,1121685673224095628602696460996822235125701,19472836635158570695597135255312326,168165192047418316386240494056961742791,25962682755250377268998695906449352,1132574708316795968929658889488231364564938,11285505692341840140276598803680142586545444812,281709381361361985115264974,26726635662266848566779677149347519944102699804006403027246640934579083216,13631047040878708231298012071335889,253903155390880393487114028084201232338,253903155390880391863800549596955645907,2099763927886437872923593250773,5934523216631852802156903693170636970537849432629149177814,1279607931579280019286548290030845035812823,112496207391879945482244676823769701351642450470757402611750872,75275987959136307973373666740664628802798732187609,28640545140307069604022170619484125,233962301564951799341646976434484287454,180786690877116401986188172019386980325,148890737051582782423442310396755089382,9024147946090807727622075473780297745745379743803032246250,212690515951475500046591039888205813739,119644150667692972329442008029144815597,426754503997075399563646958,30830500683886526202271074499336175,43568329291209595747317273659971568,114991853009269198964984375454695954418,70711061321100687899984658731799906242197076007932347102009331,1229767792874113884974159809454396609666630715841048676842703186214839200758959072954766589648553045399551]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 5873032776869838888989295462336420470202839882410357183674616106420737921112450025646588717457626716718597967916402254720227096612227856791827959955565250334098691045463782307579152901255426954621739061635528119060184660038154427585189854555831737831210603959388937463216305048494984836202840891134372164434396954284774220476041127707356343096716226455797917050354677551248007875216703420624556878306888494682843202970026561256107499801085726682864253714790739221946358460685946829976096071985325885748289219360699972055813093247003848343668236645273629049519180839029364742645854659523931633386165679370950571194140430923519019728015839380758712789643559387901137149962559622385969864818779643048883477262895741036320246402006022323776452453815591344087715256683800748875229230416214658568685550500333418580181438388235420702131955908074088244540443166791243284521704790793976254166978780462985942717539390355986468937942575038778536981126733768785776516493043497311149397565242378571946051793521566149494945019333078140114829512897738106841625721529802768251114243073954190209304551436383920842719924397049262099723696814577241187889435444039038044019607793257280635919955424919449545883093304897032814084039520533572145321640200378383800642577043995193204027197829246846403348791371847937632421401483606070438338974363714996561749700163525583263853114192317858765898327869251881526764486500287416699883129336394065972430285295860220273791206061149960684332106040049373373318901151883885024105618181896128379123493427047132340648214401321090491173664231858160124108989104241377698289478167042728977751981246947210705295373675699071901806654917026662022353544390486167651379581544892023976691785559315440596756860418160273364982889519110092771065563218997417256332510286840385801173538317377557978413652641258242561052839099517017622561848652889965693902412419941296956819842626144382331591629573627094706076942521798100678610604815321506010282702957593370910342590328201683508545726629711391510609953322820210679352863599575656744886970763854654181359758461665358721099187082408949118730126838446894963666856868491039858720192407392334055051254937079602756540032216296608071150908252928192907792110788558083705827351235079735313803068868898491374461899470283729804668858915825280232899940652664619784309184988089578594957314448962184123292328677477483874563386424874746239298121435380669848798223065275380673240704426989219188179639820930149111568883274172934541427037803528933226668122702629141024054154956728156588951718744410701172243263908304469116127347243424812393677173324880622801181887448361818543154429417271018685950322779787689918644859708996912241494520118195413682782083990845186144804715599191454581305856076527358609880324528385348346408754962471579313900345780470838584030769579950334911117998434857977275791907284342053753195035295190339713458110414752532853741397273935662433940581719444764675523034460616134806246076389794647811642028843794359004770122143714876146535672095389518330586667348166780177547685421554321139553226081326476555643788364673250516777565195407860830596204506031015787311341273542753672192725754152584852380658584500377429534735881790789762017338733550095305647624040282515237971574007281218630502798892792221599660622227942674728339793553427110027963418238635491571635694971366444700164587552607040659125033145378297620977699379792702585358015107581838515292257073428271086176819471665607485269369354026838757804754743393324008182090981881765832274557415423874364214691201993945426498369614362181519915023545452268436999361478899905568147552837479173565267621218990539282330863607602629931711412143152116392074030604583100951582666036232594155591038962663719767861302607689362874479530379407137141431535084643379224136196580553339848927381700082069784535346453722032117571371872290249299063420504270832144191686439169076159369944480450488761139999165746957276241470206859729902035253244627142607130535929486815171173895023702948240689594362855560576171117381972998769673498469117776818633112623407339935305885195006962891349763043840621484706595807000778483296648776067350471136021333887433552444813280286042222650946737283074880190028016081984376231862898977580271763419132238177059552877422187923971530482733749541427170)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [137757814862234921809816907915774863504436354095131,337644682622650938455270986836444715224,233962301555043439782094427577488283866,28559851261625537006045940329486555,28640475822921966315292096713464046,50824982311112724291017258909889586077867741494516760259598731,233962301564946960096413498573700241824,28559851264043388645290593989171617,8478221253777206638493651777374257088220441329933770437422640596873915968156135343030421703203235,3268295909090913988742438033828,290171714524713996806003110,138253748573827632040485981406441773479,2416733410593332912086616512936,552514816676287322310941097,3763488853013203693685460867498,364889393693027088902320391066228103595,25963197755236404044468907309570476,3169277632975053034082530236845,329669314529122167856342572751272548783,2009142084206316353665429595411869469874608,329668097495384043077317418143525902769,1916619177665290488667371035234983568480691,3288099322646693184499247094196,30830530399284352705286530546440629,2069001871613459173593639282677774916884918,28559851261625537006028346532829623,34888131550802225155689387042216376,82949406909125247968078597298897189608333679794617,2983742022928502853574220686245731360840122,10794834846150292915297037800674564365531322811,112691631079557781695322260918673248705069622284472062484945340,13462135325957775560756487907584650421890601732506962368957,3262528767366558659941624613215733817499558892930117715766131631069630,1101580559825538052688241634982946502166177450197293503,3268293491239238730687069657538,494475455060638104598878659,2060145019191591904061881326020,2060145019929749903983484869061,146231875312791720164195984801503910343,11196324490950294882225766679309226676273093065,33870805388268214731,28559851264043388645262002928753101,1125543340671128423985212530465956086749541596939688405,1303789070516928687012537569527725131410684910028632437312214898268535570689350539126797081055,69453588567981377485908101422935629212272129876183077963694821637157022735431209217050596955723504121,183031464751641103536498840779969777617362364013700942594155781669460417135752417149819391]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 3503244883557671758444571859816931613433859084047616351372008524831849220942600653343800161078712882581738161385230820407034550373748044272482366064458915388247683708136600707311726152872459309773442101395133083100464143585850679124595710935441602066321147940076707309290391219351782860721938460932896836341327634601898064368593068281237624025538667199036239883903775054260999744218768162910106570290748710429395836177945680559106449595962462299269916738308741414504654834843523009134105149646898156298716063224765494523758341162591049388180765670475051464344980798728092189669362279541111158568149546497807106104673872977783294562029319170094131014182162589384690727162178688341348109643414874618716227472530851330800062808358911293028308802445389529817711773833023220194064921661799953360146546291689759322975977785239852338231921448327008038139516107169807132642542858086890607163667649348394081823262203360025575004300569075742615711391975177489552831197649869223543437004678050251727087779786621806892098708667192855967344077436277911199617957862132379301802888969564874750270503234005211128510300554285424286446101146512741239092849681642325138483009882166534044814811101622547513723648675695371555312221635795258661495166689272967758146510677133852935513385861722376804196355143581771052525119140376665940002143646910179269020704669655530857885563933327866445044241635548627826287635025057472613758298031581583500874306297649176081931278439624813113066880642011164611780595111730628489789992900865298640074434942736726624102842889324461017751224515882791895465563018696691967902964006940448709360234004127790504450499151258106672206097234118350896219943280739182166242691762251702778414509532946475159716403763301401255267238698786287217007049897048756999693164808672952733800381268344671405256558555024816871686295445894339413850400818419256339180277762521935310935416522957174300454561098102559758794700077645698981180769415085636967563264191397584822363557943659274675131579393437024855899747742327040549078150544104219790626460290228378800220880748194698777458688649183837434251534482940955651051907432061975372906170601003094131459856149609844972139386060535092761339887363847972339566279649815846637052317403004055523676864522700668027857677400725803785078584684630868063912087385484748366692211366372291635831377842427166117850570623433701325539103848180068932325533309652483665770801272205670507559168344666642033316097091792025718133875611741258268063617387487836700144377587318230379652804974797765086109563288164667438302977763719893139527708862566612026118360403355270342460162238822783863676723713773942315742194676649140563487675185872459094192316222104895628722868715055580486073426511651848433763967764764500929587055787962797162560074895462934475959763483157816421470091181610861611873387682009055090951791815287711199098935254412000295314981662274058270982504796652354076247522260548026310356354768135749998434865461520560819541683700107467738869755727832305602462670171329192919925)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1034939117892725394407922846989908233878865738212457103746817146340626682821350372693852133937,25962742186043669632255315518954035,426761587546799704031468085,26611719850481367213785215750380087,1676260544721728074391595157166590254937294052482652728,21294430418506025786934206514259845263562551551954648928950841,3763488853012987520906568309311,1069699889406013868998261840452,18198567897909717134730846544916918700862085701,28559851264043388645290593990744649,141579090401137039014514891049058802252,128626952999588363535025632936630347485101756389966,26936278010966315509361283783072335,579284300198148244279009890291325492694439033891186931847733025361,233962301564954213651403263746882574931,4516285765835347066117178301012,2911754666534079754208972741205,28559851264043388645261990043359834,154207324466651184736485972000868932192,1640341950177918161729148370455958587070914399841819235,27098557114181479363932744042617445,141577467679631447784695923112464357992,5934532196097912525096855196085673364538495547632080132714,41296649940313950931493076195351150,28559851265248772635991076624145009,4040897443360881755720910543476,11196291815866810011968004041531986138970036854,23853213104339695100575195242535545,9318294316738666427363930140077764900830021931727238470269,1312270385937460642126488899259216839318143,829421885018176231448334187833915222296103708946266840945214102144,233962301564954213651331181950702230147,4991680133381271876496947714693,2015865205591647052364411136091317628068429446899275917414993097274631425255119497,30506011840789780032247877854730890,212690516020836410021160787351937489547,447606166437992490392351740450328299844841674001001433064397707918,546329209269126762632302446688593689638892361587204096438724303506,750430433181945815379398576720712732711729806218020373497479961238,903462353947781993121363284607854795355786599695926656839400823452,212686783750385253642010752775200610975,3169243775968500065764688534177,770166844083804960570797980958512424601176531058881099881182665383,3307908780684068553995091122856,233962301564954213651403263748224850603,233962301555014424234150003593870056108,28559851256786291736534893338335919,233962301555014424677034017337763699376,271179793743935201531046476143653558961,333656836316633305817552518644018420402,2373975297808347677849115158994580443404980,2373977956264368961869319504630104678898357,356243407552692432836389369606797597372,25513157709174282682218376104739414928141933905928956340705984,26611719850481367339888204340009666,14814643900997854948503411300939791684931935950093614473290959047417250459137070078664,233962301564951795799818077683256171210,5345925186646383865147305596599398444965629787864856533707,233962301564917944548541147577282632397,25962752060549764190503218990455503,233962301555014424086594065402703125201,233962301564951795799691952692352555730,26936753373896624423361110571653844,340962721732670634246023830501483354838,21371373725824522494926580266962631133649178872356023410763487682337571782849751784153,29856905399153564386058177745427163,33103358709663842742498945082858204,1053712734362524211881893230594688601866209169718581983,160191122265759653998023243952083442401,25962742157029449979516414812232418,2362481157770993562671717093,22068687848796336359231651895089894,29856964820279729855037263354239719,417973296122710521150444312022838656762951124880204402070370648345768376933097,233962301555033768375573552548136000234,40891804034950016707948960175266539,25963197756447100751516811624717037,412536044624489282578439952950215089041537423077450491517551385132403728325360,4912455596463658589289255049970,3308064747610334083452219366131,1484751216127785373920747068845963134423286490103028470,29856964820279729837040461594139385,116933601937926906882782451130246118097861403417342,25963197755239946611986586878253826,244591987919674398055266631612733233924,13462078443947113989938230322477161439653547925964422650629,26611719851690145459447255248673545,2003795266946833325459826622194396784139018,32453915510861569230414072198470415,28559851265248772509883690526350097,3054503474229318593818809633773283259456275,289791501060241607873256039778228804373,289791906708468739755433353964437281560,233962301564954213651403263746077137689,4991675297235109457012913380123,289791500535351403258168309819045747485,30994037522091017821628415673834271,1677031144685535290778904084764570642160417,233962301564954213651349200759338048290,220665883688493256400344882080453663523,244591987919674398055284683396248673061,3307929335227231365466130160423,265862394982954168886102676221156924200,29856964820279139865489271227325225,233962301555033768375591555938642795306,40891804031323239267119471429131051,29856964820278106541585164924263212,303081509101033622453144798920202885935,180786691055414826935007816193742936883,5486522377953713192277177360387315661870832436,29856964820278696837386727805328182,40891804032533788688447361241619255,26936258217225494326579274665302846,27720648890940143435509883432857445164156663987965518315264225269533219718,203122119122392991231384455,30830530399281401442425111318010760,30830530399283615249898735058951049,29856974723799896870402433857526666,366887454814187672286943430155610659724,28559851256788653135966705682488205,253903155380969618437501838969024256910,896908658908743639569587662769697613705916461217496053691278695312,180786690887019920381739585985157634961,233962301564954213651421278145123621778,2177973983284185192088931761632634967268243,28559851227770596326262297649486741,2177973983284185192088931905767614252424086,40242766921589124326005875112582040,204715715884220399208252957143729347482,30506011840787566422932642013617052,12359181531565589796003244161969692626770419041333241191332,233962301555014422905876326294680804261,19554352516916114406294420985224102,35374374528327423139978554136730535,7562923283744148301522507027802811930453678446241916799905793638407083,923169841803737347648079961445771253471169389635602922533844163500,3367464108536527704703445375919,233962301564954213651331188545892686768,3248480405686282557185776163761,361889154004737712642960722302795154107517418737682731008123540313419069791154,12283359695003922373087546697964693971963392960422878048601974188080539884730073310422714370071482,26611551483382321892399853842045886,2341300879343272075559443289185064362351551,2238186924755900452092357800081068813013015993010528254948961342853880420453424072,233962301535236399153384214796618800076,30994037522089836995798518816283598,29856945013239396743133605307784143,29856974740725743986936139547646930,6204293302309108117670300084437920933144674321605944679379,2983762624907603653067801540101091527760852,999812545012223927210835572253728060613262038123256789,1406950368939949107073995426726954530306998999320304599,291386100670749795748682712,28559851305147752388260081185364953,2700646372324643044323293344396238516394970,212690516020800142246590349681066220508,30505942512518736718875538816244702,3169277632975053031883506981856,25962603507745049926866827702442978,1916619171904739492078344713588810959592419,3169263123504034410500541160420,29856905399158139610951618959678437,168164624130045893825185596727895530470,291120647708510662520543302435426999271,180130758225993949273053498621294877672,2482865656764828064956886512746417559444457,40891883266741374988945834997717994,28559851264039846654222670534548460,4991683760158784794366862728173,1604408734238964923575778960157139717014373053010910195,877076629774086410166747934271788569830662515753605264844727098356,17282603799063355922411491909966837,286540952569156777303874550,146231956491947736341716536395608366071,16458864731231467667393821091011254652147702779,17841690623902616971821796453058047529997310973,301058687963402734633491454,30506001937267399876005604162706431]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1507730542240600129230672615409410398251582645920824878363968655800249961773836393321461293935687792043954090538760572959067966721262176607881906235979050354238697797101718659762496110569000652965992540613942473416561979587801055686106800224062640324449707140679452442566197659874040199026920728823915838792534248389457366436655664195259357608413690133986317602976453132784843586784162322794088115198433389633899862155962095808320087406402126064586604204394175778545694095157886630222017684573934581746207878848770886815843163978352787806483328896474059644378003146732929044030386769439286334459504300914286120493991327685254187002197008711619576018912463807166329684961671339136447250887605129252903728273647549955700454234896245156337153367844226474217057431885992888981947252444084574224034028754183134117701331860867547277134855039922242684102399955853200063014904387939737497420005010684469543899397295705727564289318195226020626505458378210235955428271602884224845936162340755634674158997464907820023196478216405114040172674525531319220552784441665056558549315291088310460622798002344046565278163902907645572632640282756992756359250624953985259151447974512965169636757531084757154811704511727417563114092972164649592718246509778520459106365291670659284306465891112200907827788130032481593810585416367633464510659338376286790081288376456347716034066906432520155101876594789906853627407662273334903720640379283148415525925439318528784134438979081112794512542380710553226995324531959736532093883891911368243612766507430203885293750859376388633413275029034151789161426333459219739208987458266582747204379517272424886424338581240934859202767063484112627639339405480884560810731672663488824237336854139817092996388011529869178590562576032194583726360356901647329124763751351239902644175906189050212495498557784290431141512978483566975089461266290048736262730987146491946850728449997925476736029024954009520300801863113528716939246742774868280190727690584750658804356381765950211627736544074282493338298634727350899812077708442045650128715368034331444927323930001843387856050137532875270206143440665440590373772112335598225843858009154625887348752432701971086069388156221876815616818029807146277599104317416498860347904919697622604668820366331544066194527840893936014859723069123114868722644289352298911434719111709778771104307612719390092674841795063434647791778988899239675617602197382681890215108001156503110733492007339809351236688167226195341548424873355452607571985383936113376098083253397180271879206286204065208133590173393732096828825163072262011200711315396508455198985901619146934440488700944976313853426854094193936844659379047018939366886335578417813387463854866297856507845237645575093763691243107705823213622033945055142144729356242671796326049276988630872421363384271124297434740042473969038621780605541937406130644032841007823984330921808715867675197833518945958321456538362962725820145673842833479949999872223287873974765194489318555783722670968318526941070018087931488871131006410548369623001496860505195031497730610074793343010869899896374674653082573636491663675914738481683785102740852928070535539414623725951072741173595076616517884184947099788679361633590733194001285157644190827841198527757314724045347514055839112250524204118651862158567843762648392295029717591397387774604813236912290295654464311477203835010331395958078247323555755275806879982181709386852102648183707854702176839319082409399067882338653706607951366239903468040682310164370811858991188242674405795566195926909077233107896933553634728499938982107773515862833408897543175249259252732099186136913412100065435467691044172203222307780384137729698210075090380540)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [42270255077785405874425326376229888,267204042413426297565092866,13462078449063261793960474564736563858990763442909249018888,148887166574932111594020290261928647689,9188963373918006344402337810404994071821294602,1034939117892725419737994601730255992214409342032930961599443432235585445331559490116017822732,126335341539639330372060894407947782417003746536785674602685281819457653820269203776707597,2177945402042659228005224057624114099657742,1481023852692765045515498871506188458269711,265865153113353232313994195050068188176,265862394725460222125504662049791679505,265862394725460222125378561260225305618,180788638632245757875822267839054879763,3644649025912854795834472438804,180788638632202235956380629797513763861,29857420399139886651762124353084438,180788638632205859044040270385571437591,265862475864996111236419550145910676504,265862475864996108580088403531735243801,265862475864996111236455587739022662682,180788638632167172237076826764075080731,180788638632205859044040270386108439580,265859879637329007245452883656629034013,2177944739700360551518347684801256656215070,2177945404801136274463923866591550637612063,2177967337063066725575827139696015452937249,1481020527675198792194150301409710633655330,1481020527675357272697252410414728921488419,2177940749988112423319123548974358054050853,12132547401259131579756516791484265631316188198,180788638632197396563302967981885496359,3307929335227231365467203902505,25962742157029449907472015451135018,669741501052793603087434263608826733370411,1366734840804053956537292051786639048023084,289791906470745566143690815281185594414,2177944739700360551518347324513286466575407,29856964820279729855037263085739056,265862475864996110203437919611287772209,30994037522090575153813840025558066,28559851264039846546127481236921395,1481020527675030397288777894998600889506868,25962742176372263093370275501612085,1481020527675198792194150301409710633851958,2177940749988112423318090333147846714858551,203120789515474282090863672,289791419692917496797961727574533381177,28559851264043388645290591843032122,2003795266946496588842850656000175609650235,35537188440980157873470171854347324,652578758135544905413489452709887505488955285553028157,14274121330313343125339654678985121838117854270,112691631079557781695322260918673248714741323989294275235421247,999813277591905156737982758395513572904046469767601216,10544766670267242386942049304130732662597534450626089983041,204621648525601571581005268208812286973050129783874,137395427328017941342563295300609867774393012198467,110285931878391356582197666578107274823703385764236137333267524,1508689151802440160644845987656079521755592324120058950,128627042768862818833238919750180588479811298991175,101247788698507840752970481913238579829062753855411125547179080,66690577303360200516638482261790904947753847081882024176360521,3666829220424963599136722286780134135948775918557384167491232528964682,1808428210571027215393482824821751913727884437740803216775827444203788370227502155,51022130874354311663872596682475421968133682236353076424605792034395266124,615368037022101022069496913,669741501215052879916647627000404743658578,22124517204281469781004442167215627727972867155,21294430418506025786934206514259845258726553107556761010805844,2015865208242645584548452513384002121045210328436902391910224078180513982258977877,6147526108626500119588033140496087348222682576366977595083612700023894,21371373725827172981254333629940541045138111749523310681441232290141479550009707961431,233962301555048275485535035486210890840,17841908425220480307113070195261373433845914714,134831243016389198990170087886631731925356088761437,1132593318563550988392543368276322704170079,301058688539863486936915040,310730685896994037305711714,30830530399283614961624373072927843,334985658515640696009444645482486045799,923169842122553291196245932197259929761656193653225314230089555048,29856964820279730287382827313306730,26936278010966315509361283783236715,24989711411647998040291584386440301,138853762651571832574418896435757496937997149674610,233962301564917944105729211209777716339,1916619174420104947247400488944913374551157,233962301564917945434038899713799658614,30506011840787271275027462660725882,3723878398533854619153827798139,10029402189484750481129549315567208069298401996110853315712,30506011840787566422932644429536385,160189823726045711463081710844266060932,70711183920745784048139991029183388567798306712260142758370437,36997412994932236667391087615384710,2765980586773215579644744580595538793340041,2700646372324583594187187975391943165484170,1511632615118552230997252305596038776542370791857331343,2765985239720465715134381707457147817958544,1481020527674703577491629095762140265159826,40242836255903469112285819234065555,233962301564954213651295157563810946196,289791906777763158809924283651164085397,831028818624229345171659211813137621664120117556564474012831063191,111665537438054550041001845532671122586,233962301564917944548451068987665456284,111665456308474166382869260911164791969,228513693909444056784837794,296218262318461348289453219,15745240884877189474390306257883453082721950889,111665537438054549007966174004496047275,814199645577082943169734093021297661909089167570508976,40891804032533493234229237238242483,29856974723799454148540271345179828,6155190601164376926207446784060828555172514961486972722357,233962301564946962457776901598420671670,253903155380969618437501838969829563710,271179956003212031039557772901016673619,126335341539639334237564587319338952138569703857739914512626189049431407916854562686868826,17841728756130908360408466233741715984406289775,175077936066153650083199947704336930042031423608774534606235297079938185080881281612488129,37731153544925192618686987625575269557530987499889611271867729769498317629200218079589741708147865294596091256307,368635810077593230187515162228009045908205869835201984968656690682,124685040272194291484682140370582123688316319937979144835479146734854531181441960092699086975052815871]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 24674175956353522261285430828615379308321528843227213167144591616091880100976644076934623389226434509422461033452468423988124589111819733718001060622384537266252435593240838669205133691985948427300407741487604618504520917188710771251542933378993543504715294577762936050259380698631390710866014998132630506738522525911445687936317491646129056087165975624741212683001522340544241300992724356469196079082392251568192292645207322156385700932558250314361793216246739124753454035942184687378440500469568155332023081491382273687777618805137350533278610132013022287501752059128597604418781572543685382708025430561719105251388189192085216858425548040562889664835585518555303872606051035508333229484521281399897000958020806819952074796656732649419987662870235697993705761943508581061894041807059031860327119984752803692481847787035248335487167025005512651146078555238712284829991838426107075108805631734742234547788280100404247601084129130210550288171072288448599461349525633477258359798673707558485259203210145898886016350656774714730478395780131954078005952107532376515508335463390457722938215342042019154143231591983052926623310259906281037066131170875883674617386923430893913393051197384632590037907557282001505948743562515722989376782379306290816979832892872400099471240319813206681963304717358505578634460989973895786181771466410548760831127488344152366490444715950026353614675181168755662123855352096267063444000549732677570637433207032169423802230840980974198036372895770875262802509289584208208571310182867357892581231332257617589467093752299856233052351548951018029469309632584938210395797027693416001349078617238780672881823744329504042812151656722740533427890731017351690987349782416484078138333392934741776451607644700365884155479441097818329871483329104578201589444070893779759407120447079927845201588131037196584285561839493711396034087632581704892761758808002475728453390811438018086163189644649863818865864780007837955302663533769692572829335833308479835026050150938107078741467395809135077824589002064664021088708393380772846079782138846188603597151573607133047304510769974227864044165952181260690235859628759109735287690745906814511772842130500205232380847581018111307288785874286791710175356278206962212636326168581759249445861743617005773958548557174561323028253920877177901079231600001484310594046956860197739438376209677999728412816753023026318411031698426248044934951989415682859953446002919294206797685323643640357280286200863174876842466924104378158689670136858764719320517106375104713448569539812719952376964277174190114331979881710090715235816322113995337102669448657446562004920882095788761212177435039449510197667701757588147811553514304087135321257931684630731079924975302807984304391383716027590944602369743888305812803061794780192893149122536849256033730544937347758135579558592011418118741645929388334650032903511994082691865876341020424229473455766590363382678312459227263947140131859665015475400710083573355274110336429987344769799815220165131552237675680804308575183440504464867927003288699228274922029670629167749094239964973454623287087251830835411715305346050889307698974951654744632669998949903401773707624019692787086268107228284025296936012812033770425919743704917402812407130214033637263468666344092844969295918494559070532819375566900364709369977140374665147376093514980325746983626595500313594)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [126335341539639334126678318447214260671345534863595192335240836124064311446389727206415908,15421794621538004195808213444155091286532411523963771834251096286879054969329273642903,717520339877744018984399677412856176086028229652233064873393135512,7405826668992391340346961985551715038307922560545332502426,126335341539639330372060884534518164528299009081373524441663438780676456894452837430435747,233962301555048275485535035486208827303,13631046982843479695274980284571560,13631046982843184475312206893817769,114991852682378066485802521503426682794,5070913132336666471737549823915,5070913132336810586925625679788,310730981116956810696466349,301058689080295442221375406,267204042413498878217428911,267197401387401378522210224,310730980684611246468898737,337644682533547066676229110502633250738,13631046982843479695292574618361779,303472702445580723481223092,303476244220442875715133365,303475063628822158303829942,13630809326163887318780851497738167,13631046982843184457297808384335800,111665293811454818087867946024387485625,942013257093228398513922270809526373457850,13630977696887348663505488553222075,111664969292901159218419305099337670588,4119728190254785175109496888739453201405316241396508991421,159314874766326805352795246227299609079221413224382,2896595172687336682424462576496523049246655,61388599989791523631602359567966711884991131885504,346277523810353715833457414868397268929,353588277787170753134428353699939164098,348935979801923547579265028988957958083,2983762630992425571784445017164668124536772,348935979068975989265474135030598049733,303476244220442875715133382,299315194427605412749255,111665537497475671779270278922710032328,8141604115734284673747855438217049466292541903561029918665,6155004988624919798931068926904939734461737774828067561418,2700646372324583592978262155777313990778827,6155004988624919798931068926904939734461737774828067561420,2744202515290463727187366916464444525780941,334985658654310537018569383787980136398,2765985239720465762283669354217160934957007,303467980079097853836009424,114991852672542246460121741908536991697,2700651024622568832929819589433910812221394,73927781721329725929363383126832451505484543509733720483438547,22658951085119932716022318499387743884566339540,13630809337045252821073622414401493,502882985720602088921287632070725633520838629499445206,111665537497475671926682095327388901335,13631017339982825376351195290148824,942013257174655142537957443771291168415705,111665537497475671926844229313363189722,13631037147023453906406796657172443,13630809326163739744823856257572828,145567342553476400291088986850192531421,111665537477668630707784160774134996958,111665537438054550040947802336068673503,16414290479375632019072277034455107438688346080,111665537497475671188920425368475934689,2744207168237624729785249676331627075346402,942013257093466083002350525552243573268451,13631046982842446551503865302491108,141579577327544514608672477681770831845,111665536883442903560374632556926902246,13631037137352047385531754418020327,13630739973712703777195690319683560,942013257093466083001464919707118929453033,16414290479375632019063814553717805034464911338,13631037151859157076774522909925355,114991852672542246459941586925909745644,13630898457845682794444915407593453,329668746621615788909162648736705552366,303475063628822158303829999,13630977696887348537398101916819440,2744207168237486078078718141623117907501041,942013257093466083000136718094017558781938,114991852672513232240450990808343814131,22658951080466985069684357089443969919607906292,13631017330311418837444161013030901,942013256606450568026134462567014590324726,45602090370308726806181802805811389260364318650353918900707319,137757725544917923092179274930632257687275208712184,337644682226471439077039841268152410105,1125489630262943612810728298269636530680371587438354426,111665456308416135286746208152058863611,502882985720563973308183981054411690000481353822478332,276466060060381121107821696985123176233188313882237402982958342141,7185102254261997351483539704759031731804386166518483787214109796311038,13630739973713736920984399635554303]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 6352306018477243691723817501784123754297974863315004055234938627225593123712570928225775678530596708339459405047631167614656086595796219600324675189304119847872710301997038508385617739190464411300764768192140643438964200158595337110916952827898671490725802418823303885034697909972288371760152620962571647653048744380229492222189555300942184051226842223323208184335814245790666163833163864528351080782552704589644473196518821000473175395040725895631984502062789850000611683020103528742850469614904506791308251335725908455308902304974449847885577081917764783847630372706253615679496803854181650109729374143709592366146132256508224929630720817708575255997442795896825948061781308768547792446598862931432004813719803614502775916081336843877368492876299183311717775207330119522677981326107062361259364321561950464484999511698360788608838023023083327914698112918881481436081385621995654858907366468309918945023564442125416713976267157618365819943980426736241850733277509556196526312024655243806449090206476133730115444225265957645743728053194231064162338043058938177188940321685457120001437087752758559116894311131587512181706096231650463601854981882199504818204889138224507757864823015996662500021441575456192804838480483487104903975712710750199833897666288260736341836463246384081045115877533260040668113391160191105934429391219940633478979242761306256031723853590255009585938032285952658260244975427417956766044828555001744951860133206953340599095847437973713634511051039853400228747046596714831657676583502985965551086608675405799214721512531622320219098755861886134099470565149740801290930009087889690838127709867216206740653351767692891374655020055631808630434416263228266849515964263254964745122351269342229091975666203023280421101196545837145973739151729989340848564388584189616063329331008640097941415278570685588015880922317710050315070753549137194580556520412937557571056481160339474922934391066645535648648061576027444482703113940430909737088331305708352895950867319357008323754057965082468511182513771273720023346040675148533521541456623127052734365226068055785600431213707476709604497640883272028284933283612187258782577648521639001103928942838724132544074699808299641167827644403695526483848162098771231878712879609933550787817839631151954764949591941525716167820511102225474633491732184436777574666361298926492363934752694877027816065485635885291731995125834109100164274337326178566047731818000205167253945884136367730778559565903272114812170812597855049336996469197707730394757877062043180893385271072229512135444999337154085241709699989428285488244441475462058405232403488778193788459719348233045581326499705120049170314818055017274750881464081697914539732999919670955376270960619332319281351316584268415862245710809228350503586153634871944556432694225303590571518360407637494540822132635440910865904248294065362336392165087581372334413671366432929764329141855048263437695319039814902380906801001639452957983684540787922645828383077532157589715583267900590977289349559421126169132654829380842362196237870539400195103640527219780380473733598538754097325603071131326494015949598294627087442914017370735683307646185557634738812236549154686171231165869)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [7493442418580300857776574915859153679110217729,111665456070731647301321413994334134274,2918373244170296530574122722189961132580867,276470278787671789364716899488274985141626966596510654383331057668,12555724086509230870525924731519793778702145053816010317830,334985658604755453581369515287424278535,111664969352350090383023922613221335048,942013257174655142537809833789904473038857,16414290479375632019072277034617241424662634506,114991852672542252953555821830968975371,114991852682431259664587422956142993420,111665456070731647891509133562593943567,1053712729723664317586762456290786796467496110694801424,110354034316701326353849556175514645850262022135825,111665456229187972920199960327842177042,2858483543210388812210664212011255045660691,111665537497475671779126157136221970453,13630809337044957637139646042611734,111663590089074711110235114817905074199,7493268190019941994120848245194287089386102808,942013257174358036928528808390127302713370,141579577377062116179997616685188390939,111664320255793842660203715959196753948,13631017330311418819429762503548957,13630898468724834273060508373131294,111665537200370061907913033391402819615,3005515441464371033440047278169369773088800,942013257093466121688419475078146193072163,111665537200370061465173161223863967781,106870599939293575574974871045196120170429958396391788941221927,2482854357028730248949022736537823651045416,18905196561302594875609879279345705,160188850170384737364736131721421398060,111664320255793842660203715959196262445,111665456070731647153747463603680976942,111665537477668630560210208184458584111,2608766841600723314258889258519960332981702350091057493534059864032888052819009588,12359349206360820404413345754521984799793333988055610826805,10691419298992927377079627733100560887954845483400277008439,13631205457300329122510187444576312,16876708012936655658138089841762361,138253748653061839626570060797546340410,16876708012936655694175682953748540,13631205418613522159066565948219454,13631205457300329122510187981578303,14280480345832664691471600560119872,19553956370057733232782993999274049,122042880551600788511972017836168789564287485059138,137591406354385352750197237940102897731,16795568477047544617149204156391496,13631205497199160904507640928018505,1287143770524652111916191732727567729336950498347458634,160188769060559410229652132698899619915,111666835274599201544009866655377399884,942013258228874989770076156728818555691085,111666835433079704646118871673665232974,133601694106257153526061411041500733519,942013258472590761086051163556972062842960,33749230038645881592704114714867348563983920858215924178722898,750416771364233942314378929834766261692681236202549864337085309011,13462060487573202168844290507717562710952389959264718299220,137591406354385352749836949969913258069,318452983526398933205729776010443622929983465709596273321944252088712352079958,1132576702807727712372106345705548247244888,16876708012935622676507555218858073,13631205453677241462869599386902619,38875138124601944301394150645442066048716657555968384818590288690539667548,111666835106204296171603455545633251421,11196106666365586420760523967147959843024019550,111666835274599201544009866655377596511,11196106666365586420760522786394209539027378272,133601694106257152492845584530161541217,1312266395981793884495577142684229061582946,61389492079487166862234847695908111634008910471267,111666834779384499022804219085008904292,1132597306409847179891615623026779621957733,2482865656764828056489535024310043553308774,7493703804625374118810962275131840383077654632,111665537200370062498334951136744218729,160186254021955468327500160858270998637,38182514079275647386849442593758910000976613788405942952922073090838592882913406201121724214771285420963553976609,1219712914843095132535783231518440028119334,2373975295212120008326977044852906711589160,29856964829951874281743633144521001,942013255957413460710314188798416869171499,63217439649043909349624665882086264625129729564975,116321486722610728166379174649381790000,233962301564917944548451073385712034098,2264872498209011276818671402948241218997166279668136670625018184573235,138253910961865941522757747793333854516,10749917537158496439525922021212401203619045685,36997502142332281569483576286912823,8631721352673423815916096036596668242455697754864890159416,14199400234692658178357678374920505,252690291335751891242197306,3288119874385482498208415916347,111665294049197340120840761956799127876,160186010583483930667903439726437245254,116321486722592584833307149951210398024,3186817240631156362669094898273012508870264359452597054355864769849299938091213130,6155190601164376926207446784060828555172514968084042490187,145567342216750660844008474889596182860,124238166257454437273059385295487990059723496497486,40891804031323239213012503956857167,914764083179637623119984377768949938954576,4991675295168767875983320195409,111666835274602830830225904562031829332,2744207168237624750337431854055648849568085,104656082582920365895943771083180840042488044594316234067353945,69453588510942875082667649433163225570174511562137632946026874136545560551162340328474029532897190246,760271519935024301819820808338316054994406103586253743011165118826,1219656418840022780357387347734582108725611,914752782875602654252974172809377606803820,170160738060645488229989625285410300269,20771574470294228995766861205610862,19554600181095743986163811494404463,20771574470284931116109576795332977,170161387127459739101313575941492187506,20771574432808525946083821814554996,20203667001391982223896338169602421,20771574470294228869666071639236982,160191122384615200085632346161174290807,20771574463031376198421801747095928,19554540724906597173267194000449913,20771574459408730900373013766873466,10750222451427067841770078791906250045023330683,165508440055562227679051552311326548348,165508440015946932921271198801464664445,170160738001186884478704855398286107006,20203666956652429018497787180097919,165508440075398277952459817725990281600,165508440015948141847090813430639370625,170161387127459739248887528531168600450,170160738040809433234214877022307754371,170160738040808219585992739725178577284,211586813468997436350669189,3644641772358009209633389453703,157122176235512192336773717808657832251700473504136,3424319714969403782463627883740681335922280683527972773532442777887115,30830530399284352993549892046987661,16795568477047544310904429495198096,28272815586613677875154271835796135793854540087842412932801143416933589397,2983762624907603653067801540107688597528982,41525651341533225252699790910335647770409536383473295547511004498202763672,28559851264043388645290593988682138,291381968509807367283810715,29856964829951874696118778789929373,880050891296233644515005020712300486953265543965155744,93912676452200130997470506279808611985919076213153,165508440015946932478459218462353138082,7405539325712880667423898324263453566302277489296809599395,628633764318536974414089148325885787075312225523684193754996122022,170160738040842074378936443396257227175,11196106682981179756987216198490650856706548137,204632709760559575266820580668938252288659029926315,19148773677290574740179747096240556,204985596545651556892991489887617775736952730689969,112691631118475743554229239770173331261270646101341037274866098,138256507130108298326613224210800583091,38875138124601944301394150645442066048716657427211739072314585331793142196,111664969292901160251382919032400814517,41964882634656363241712432149412323197588729507377581327189045681115439544,15984202695711921284645920260235705,137589296963973477239544990409237242299,17282326494446532319839283185983932,203122119122392991231386045,318464910499004189303816562690951077064747478252611250026577749174906916020681,28559851247114885305740639739617740,252690291335751890168455630,116321486722610726837168753024940122576,1499433556518247908617880470170720157663061231127098054020337844235551423037103356303663800790,318465131584158743653461430552753963065308458665796224344981047953260045410786,750417173711827043085635152350396053035973154913182529833843237348,233962301555043439781986336797243515365,38873655215624869751641970911107805636630103908037347626419612127139570163,318465131718966706923585258520170229302481747815102232810277389302913591157238,318452983593838295197618389529441702107215229771074980235524017884632488976888,165508440055561014030829415014197371385,170161387127468200696553108610837914106,2744207168237595020428952984180159545614843,14511057418806483377043078208107343360933916524467339579949667611539113850416309477887]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 7219623091373066251879574206725870922454055739209128769544050232526361026477988027636378745759091914835746010027587366096906733727087488340046465124151347374333436478180894209237846946077445023051782434700540491341977907821404972626134009895342636213500819778702661359982484262691972695326699511372063056669359563655904116341150872707071047742906859534349246473387014787446761872432926394063985368387749324205451376750539531405478215029398794850715134377649930545962674204912757786484541735777960994625471983688905803827197869595483503229763768598615109136239313795772596345096861272207912148488680178496958019239468343021479755457434250465588180711037472665757325151632780354149529267473741918421840927911319794509324788175377477074668003869789304961349124583152797745792534770983999396433603358259993381688424772679307309863866951515089998405090635324335215936371822491522417249904881241988062014315474032118581940728629500973954384036467484961993824627610781560948766375185394385486167439907863583680284687230900345749626016668777924937587691233768451319256338840252834719460565257182230117266692513523184796148571150654028934381176314200206390287911368243539072505881618179804999692417095321196121226095172954368124617884134143363345339821893794723756694897621612929951214216783379462666214184437814326806353311594088931376768901711869348574971567377280102411620726550042332306529360214631556503855931646104720094295108427126040101912814584244519905569012183599176156173983706084303158413836687374008649161178131817965729913710270541372594229324384075941952270962535220553681172579197711742604678848374313832182932591234640063173754422473049709675031700940263922746964155031086448739833011319619940559602055886091143915377558397503121624127613722944585917315780336687851852373287554093762896717521730947461495423362429220731553475183120242028223368708726650122246415342193812823264797831482778894945804279003028864475164795933704348219385285014063900638233682066102230621060882532358878941762700527627239231027595693476277972977654021318308256848939109880964929075018382703184819478525760622926842864858997487799277336277090465521143853158424664600572112332033226670016505803884258703042163233141542940521093195689632747773072383644868791823618364475240705514360001110177275133363169342165522436982821819375023302642014028296589610997295216029215253310538513044296744406832747047572119553749948690567606569671657925046859227085381771373222003903444030776597967614131510289894709413276940751711233699225711290687892367352188605139308082292321594690251818465135887288290164880355676285288663680038534437039807040661101260437416866045141778522503066525619404995729458891841790395573826689908153521355784237680447151991729705418817764781368829144219425717045376090943468541856493400413381901886014745401284944506201806757048871626572644937560404823606204761134078544126590791792646377129817618320553109918880702792614929749429965108510809650918403802868729962995450301338386771810273270354412670738896156511542544014589389234860147598161519354483029577873846039935306790124020038142762330516645969251649188703372340494039754383100065555781915811361926667033101705026541187832187999412971799641054637031959260423998987889024585774174247836208053596065149693535224756420013989417127064569759785798228318436340205097958521471297129201715996811508339968115291910355665500384211127213507072858901060928846363988457564151365817192615290333429509996225210772845870814414221336928460871105655448716093754352718816298799509791760994958278256408258947447468519929159340013381062955117018004150841907584574212698454)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [14511057418806483377043078208107343362761061218186305567409489823249468022050623070720,133602099556340123725865844353060413953,1094459759583575608427027323391711304360451,271180036954549598123215846230453166614,27720433173520402279259319500956889663186839156242455185261044760169718379,111665537438054548270060371261025723003,168826073685713421658236545055977644743,160188282262915836151179946972236227310,16308850061634946995465719339295503,1053678749810623639220997986706700991807047322330997537,126335341695279282907729433996825220830108054701593526954863186701289277216301392781747055,2983716102333498413124424842334579748774768,60517895718442495416349878697607888705131517634751604834870279591384392567,119765595121935827463457479739474796174642726099281571066258626942906048023388696955399293192144429956,4061485379271626484850650626871100961379290395721639991608154707944033132832105352,271179793743935201826572683689021154185,568963797448779052057891589898535896257908718920068541286094417138986856153279842785064298330846386037660,568963797548903444366623304440391433918654050760126813473475295051472881376366055283198810529972837524426,38182514110634261729027946307405035173020908108032896479330107249813764054517455190998412868207171170891699692524,413055392700951296740263469021598420013806909932273895624499602413,312791155557608694683891758081168106574194255852223197313574231672612029915127694382906023832695503262310752074179583]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 5412273733588583655957920218522659326416984288466064505003356698137724908091078675321524910784913095728223753685900652680929437813976787882113733216769421427379273245823059746743947936029491420468752868499478769495583749062825044326677469335336333031341285394003588376471277344422665818934985693487395728449054673871896725789905119850872692189119898408352274086008918052095096204305087091291055854744020592431729857692871440300350183334219777028808452684006612549884885221032981305549101128421525720903122440425655491928453086541487957624015042074653706380392052217090782906403157138650090572265256246818732645184256029364375256212016577150201990150953361602428319750645228460223931552079368899298473294416721917293001041258026809916826611511333430539068669985181301334925223821906370003695233389566233737921993954546678106098421066247355712611133232107503027357124184676058351584715846484017915696446498079888823623072246363651596733260459117614382802595220654720615721577686150201415150858935691405253098032266714082543214733767370351811154130324274866819319259398086072817871628051912925399359683985009377859954502106896212409140475468006468118858055576598608503068322364217934155282766260385683197178110408387447320403862097634433029990266235541303606392949631353791421430155009634164192814319682891067582152084240744522321260501379059125133274452996346670179180083325410495016976311151339015080567366657867864153522891563918135545428176749318489953689571375465986818618586916897065248486905358277726260214682425974867901761849740087651065574870214232710203524359520078079242033251403766188855388988293068027809096320977872557450218357344993389048896933913567098471168097649816221002427000534252914974465014832194264849267092587112074426107785043613799589773617259999041285054067728645129955421435188937463254566260278515450474736170578236485586261881780046254220638154688265030546130393907626185668736978159443790433370531518306274656615841080290478409502076051491792466581716868283247051561426998156508679965362626033453992811040012715125413138761718954694672573212342743320241830563109917725122646299403644890987181448014371683105718165702238534902754040582200595906884750316876042012850842112148928387060985038702562344160390645450819386365729790863248320420777899551970831762972285380166463103097335055844036086611337315435058265268345042156339596196257404795881823938294694322339163732341060605830407517918130623892885640749598081844259924987231719635938052255896136174751158282946021849989902385312108339638029962070822686624409981380759677286902916491722399714317902050333979156425248618863583820699756081416025555876028548138233322053011045001272489914818114755575703511524405194818116924980663007075598322414645700778179625790528824487706529033930763061305369652998162224056469628801272537073892394726529324098831233947336742334230343474016)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [6155190601164376926207446783862731549124495585309145441490,15421794640537021839322440673440578714612799646190616083218657593903500873015066994167,15421794640537021839322440673440578714612799646190616083218657593903500873015066994168,10259578825830626342927351248776766539475199481,210377886208024209373013498,14199400234690149421163653875901947,55661560480308426464969149495128799540319649165731327751591976908196947455]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 12617892061425128569870489103873828706503914125347050302770671901359768144205469944097013207731651141579718375120044701477294880748276613697005763193767071234195748876151669083532556511406721940150251653325339375042555525113499118396389717544285114091447026385263204404767517880442040753084871302475456464520834272049059222323059603949866940008242258524507512647068269001099141396890289488561862280907455711080308553998749407620868986390259590586478466978404423283462855765991320914254698721007876621756787790824022985162481021980760337732289213148642983823756124943049285612804142771202434301992384846046520120788093037138035478493040464703967413689315036140281042643306448023454789995926078840146427186686403246051898341565912000353233745932810543376646725398696076875450042138901920331569053537955076357636982246439775607597779900496248814432239863314737861966080539176633508437070824732849827105235602292264853540150190056067242725972027287002138181312908962347792165339848715018511188590760044565521701327098843026941577753165515867091940504388244674672472976471554559294241655864308854516086005589271792597961506722926846201165139027771978944893513830144673485877921041302794490982040062974887536235645054108032173939099839840852274862620799498647149342032383250439958671282897619684569445077881876319211334150765419520683267115511859654115220235513200567579684476744526358964264473193437608556409844320076407596194605076276587480821386805120170616067707020213986828730982030860079860940987744064515208731150950091507722695731389407663409053185583745920002283948789288252603907512030493086048827581122162274780160845656562662510359145157149460561327440750255911011594505167565608549871486194636196973942496696746087974511059755961869023708523385383285286391621647655071053371811029830899565901813771135816635641876740240508943410222875773336176075871705558029305098183096183411287279661195766224719989703475871812211332181520386733235812656222819819044100041794893050809755083140668861292616945265128479555746692977109579579075586061981358683031303699089555442453259305853690549609207118343706290707264636372181596964095624087949625196812901370198449444614285063925065024912006204304238890798312823320144111181518376879747648512549172596963061846134044207360492113345338855406577303512806731953581388669309838536713713418943365341957431927167848434715331998054000660370014961119660755682891090939714225945616616977248598181205621721677594273429064863782782219540611748423070804338522376812412013431943204180281765014876354272719483625224833627603077730833904767574974558708431673377844082040179257572101901210143572740911584989864810226304260658355380468263689768464061964805594970691708021907096337101275960999178366381797024802905932376254317200848)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3496051482825508956677266286112,1219712914843243711937308338643826990392866,165508440015905828262308180764476581620,137589296963973485504929353119405713186,126335341695266617815997791023062507247233611921710723632664973303050827623162270284097316,111666835106204296171603488532055828403,291381968509954702378805192,115656466680345478265864471596064057289,942013257093505697082722195991103777286092,1393962083348169990972089992342012802901966,11182374607736154216639841230944723188028430322590350256080,165508440055522328109363719113186486225,1882543290307995108331443897964022358126029362329701871642887131864753705079384021,1034939119167624133148764399413861908167826539555743531142107774243688983341465132644073318359,160191122146930708410642443499054835673,18198567886611116782526796919796800287822063578,10691434266597641236849025671198962012302545680690508736479,7493703804625779776910182400282205414820489184,133601044871041946749194013069951379426,2264872498209011276818671402948241218997166279668136832767799446317027,11017804162580667529739565670046810830678534116,20203666992920498844964411856398309,2373975297808317961242805341820780497086438,1312283014090218242403574071057714745190375,2373971972385519464910106168613001785255912,366884209163131229225180588300016297961,2373971976685499242025569051183268530235370,3644632099623214617723770677227,289791906074589033846644682680230488044,111665456308474166825663136691813361645,13738239167176727333794111950735599925388257262,4516285765982921018704706906095,4991675296940123685818729277424,28559851264042208053658880926197745,4991675296792387599244421015538,16949922198678202218538857945124376185048147955,164842446616083860618532788973272082420,6972804756407366298741262509465880020270571167706264391439995586525829931657574424023148759312651800362985461,112691631118475743554229239770173331281822385034789733244872694,61389492079487166862234847695908093615212354480119,1305104894896597574892597784188844139993849198841178104,903996499720810628347643838411066109149739684681164793,13731926382360396385415947527518610888613021980746057000954,33749230038645881592704114714867348563983921020358705440466939,7387438442192687428753647301948629501773664702564273222875055625938940,318452983593838295197618317690424845334680462657599791691169398962010288400381,26395459679054480833734629791152160511134030938436732189058410566674294782,5122666336635674775592896565999829831412693199854997827089917046499327]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 107683055475075464371754841210044673036180091865191556722288585491065226537271557637530821969691019700602687505999761961726995838419225920602672518692445901199239051072953075765254785373418884443668428473231400383077651933796694571259645250805990283012834090547721060124116959309671719648341843825807792133694302049647496682671851321787158525786860139162656638155905382958458966100668170964978913214518075548478264845381048359466906540248306289709608089551584197570860628668636974435539413354501526834752430239443175008629257496772954460548561093365637969016893637079978435821733820114367785741300739717668572894650346471413143268300921179216550500880932038190069244097786438523299474859875342225043288152565470359071655578925046200961960081004876627608921716849074627420508318747143473452695236504879537233902703225298625584106036666517616664658405553634438289813432107786775687419749066264327257115032903784829858330177941923190621651327063187230154068877922163145728239857418575304273320809555277495154755597167200274242321079233754048328023081129184262230907098863377080679512080285413345481599067148531061146551538315829232413430225828551528709152592519833860383771323588016095565678727299661349075683518584821706210367097803422854389762390245657279324084559656481379487812591833819445868943863536382206286227608648241147451503181925140763659345902781198831131700573990525599689677294225570190097063811963317792943903432330987656001179930497404342663662115276464155377560892757480071109260498657849730067536966004996385400669833187145188800815902278343730058212181465227073783061653373649865011617736610631932069761800880322686488671501955263028009836743972971961109698302087396657745985333857339619609275222963761582494369336571112329650587430828373763747102089660028272065762592877440282908629110724411961257843021868292673015568543086731496593641063478252443632666191121790898767920736187425457635589967487955302964831532614155721672220933650849160121407253261573580869891646716039175606490873271951607721214118847610029284135890630687432724752535595332193632045107916415713405279165839278438206764489034706877777882452604722340888829271712547434670931324983009296737348501880759351143448812607361109611829074669092215354845288838289831841801482139759225679341038866228364654558140686268590398171332959380270979054901079863606653162600974322960049190557004251485188469749689879700613207507306157319315170059613800771559164784541454943007557881199242601284210253911299838728083645989085917827267581585469181405188117017335377438089865536175221835018101222092383994882440972960322962941009528268686380534709070219042875386389414731971507347755133238584549957781212411749669540535681368907784421744414247696095138162076486450352167275444268347084741097221671761596363363733375376818493553552547920237684882745677881158758305421678691779094864282209443181115254547017051256729932783300436217855683292321500852212465142799325515855253785628612935283321984246237035635213749560727644386521273)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [183036322817168934157456112081386737995979154190319586672404522001410085819943511025362946,628633764318536974414089148325885787075309807524398954312932370435,160191041254977990715421450259433531400,14767258136421471738476065411311627,301054555658510043763189772,262368634282936730819766285,262368339135031551466940430,303082807254484881450507721479151691791,303082807254484881155359816299798865936,269622189200637701618149393,252690290128782791986653203,203120938494739080365221908,245441311625068498929330197,288963231427005507924404246,291381968509954700768192535,301056917724489990899247128,291386395854683759772444697,259948421460426455229147162,291385511419774536634345499,301056917976691570031994908,301056917940662773013030941,279291234574135177698879519,83315719020550330425308165758548380263867030448160,303082807244587401336482746928291129378,303082807254470369912877179943110584356,170161387127459734526466991446719473701,307070978079079144909124344703620491302,141578684673734938682986467189075486759,2744202515533852641217981479297669282408488,156866754083212680805108532186073802793,257530274673162275154831402,238183181284199159911688235,276873087786996341950130220,116986100720503187282341821782560352301,252690291335747492121946158,291381968509802968163559471,303082807254472787764516404803413485616,2482854356947214315208995957005962477578290,160191122384576510327207695794098677812,18198578775647020511834456961201672877943564341,2989169259780498408832808673450647541262390,19472777164470430416446889430394935,13757044938430032018355268022288846853219803366335372863545,2482854357028343953623455064749161806309435,281704510556217794415044668,82949094562575533600174427468427051358293440342077,13462135325957775560734555158787219005041407167546361391166,18198578774982244254665169811170204987679320128,3262528767366558635986149893018793468607109307687689905601002287147074,13731926382360396385415947527379936215737631605633263609923,154207324139816877968157399649627678790,1808428210571027215393482824821739490740926991351797591419496616503941223098361928,2482843722555617883682454200905085310216266,116321486722586548320776460441446000716,1312283011494050000049720523833527132235856,112691631079558147070731593644402799615396730154169244511119441,157122042202366598284178973939929557316775454189650,1406950368939949107073995426723320669208317021259278419,2482865656764828064956443250254382032496724,141576818642499948135061372315339335766,138253910961865943441291189053165152346,18198578775647020511834456961147629682415118427,2482854357028343953623159916843982453483614,2482865656764828016592769223471513887582303,2482860339609485726656179276796355507660896,218944820214664609810018390381269723440569550656215311079329695811552446523489,568963797448779052057891352731006845475422528572713276948091251155613037498144136283229146092233474287715,18198567886611279170559061625216513503644100708,14686128529440560022563277851863141,170161387127468196564392313510220277862,116321486722534555951207736995520489575,914780699340881336850120998224780402763880,28272815586613677875154267084979155943504569762870775414138744970884425833,3262538641398484126992047944875160429830059545811982982836253069944938,750417173711827043085635152333780053734590962493304881831502882925,111667565837529271185103968232069408878,160191122146889604194040999671300892783,1393962083348169990967072387684059164452977,750436456747618921207018949530779136277825185455855204007855532146,116321486722602265684597032725777754227,26395459679054480833734617733540612407439964792768352701824191723721730164,114991852999376552637523984559003674746,1360823590205965627170006773061841756673697996830900974822806297479763439531805759738107504793,28559851227770596326262297650571420,8478221260739914243887076090607847547459835779657472816601012620417767025578148198076648832215204,1219657082399335387941845049010620176148648,927985587997101245227723167119983169388361994788251818,48615614190648504690404550390113280232570749074931560268179705,19311102254584505124714181668841724,233962301555033768375573534943063353597,30600414558689961630082166520706202442464263364107889347776154372757179154141881313624,138253748653043704852192804560509053352,412549960135929108386875224151384297644577419189298886079894043939645867436542,15421794621538004317136203580442962121269920648533324796276708175065046276168285792767]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 24532136897836555056630481074571809136442346733341730140011813120779362615300859029513125092618709717767152378448154650742687925272731803352868913573186638168694087261741941328644407907081388528980218167203573732915098314803976034942569556948947716671843749581788663541182779882602885130680891112512448639987433336957780797727791551033513306295157549331460561733949661611001255557870679925486334253757343166214110228436541167315190148114158707939952794436377170520684151880094432565661271782858707278610843762631057591089799818963143518002584973457877169446469380894898174888879232334759112080643751008793451024360977878035571659955558409870312505980025514782825846404461837026047737282910527866166335938182345794169351948612000977246066154658119383411373826005085969917804695372617670252193296908147220684425616702444136878195822261474797081404496769001618440395213598810685644276996807401651458343427400662503532208007996093914611152039708067178224375041353092749364788216588692314646223243582289234193128128241662585957347594616864467056279087232238816748636972450144550823974379515686614069072603304827329709174347140374878359429179364226139765706247343377452505614138662885459192615229239119818079393496128964308457005669598230014234065215063735161706668313101380231255577263305847007922227794037255961867964199772365850934470871016015032946113528722638893805360900716017879884289160852138632032767697132697153740673417291119724336452586530453422894831428182529191837699021944847998316397173184391195266981223460794732757372292194235415510562227327228476554799567806244712269016682483987909284168741623779458147991185765379994645035665358997382490552692896077629186727844994263164867218419969203486076880728705231511372536880269805567402277747127753505283529874183890022926033878629169184511920464674995805801650188633597978495636756558727591487280071780509451433039863386255911596550048048757727171022495202931911336928621251529627974832510165949993755862522380380586279422579768869452620503492495802332361776175028270634942911045655184669667508268400752128595760604306405486455692283034821459253159927544638358612294531910598116085769588236020833120454305036700661106959204948000725367605456371066834069402114356575567316653426120112559931652459843588596100788584843740755410285050200853361741190446022759380187036499395310107703429274925614378436474705592009438556412066789574485866545553688894972009680849865671469699020658110309368288354216009431991983594070547816027159439324260140211139407476425787227452366264472489377656059058699907315522211984577881751235505419318326763491746562558326192772065975172222745379221670091225378270414863811550055768836766329800189036278723617819704333428625389704482163405695242788888282503580302143459442523750080296932426286462118651013142510470522810220375105053327960518165985536254590610629374363831653385430659098389821844930231226399731007912900329326056175787851663564824410325258851954743698801773145954764668489592118203620297965383115790763287914441775344249951231586594440493493849973388479823625456669680650455432977699428087480108045644193161888723799608542818905798886473575978192594867315145167371592780222672774570050443114975201619304049283136933487437145559774415494943988513470014004234303221566440746)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [126335341695266617816011279225324939961892888129357776838096403277671316766370632126540296,111665456229239959534654755351100140042,2938984718162937952393081128013986267994882708694412328745566108658229,318465131354887278566775148606688746263555249839583963631968890473289498077879,1366688977407418932066323278685707166821225,1882543288761963417619165476128291274569082110416665624537031171095040126741490539,1882543288761963417619165476128291273944639464126976818919976984179742571791231865,13631037137354113817211165375474559,18823740007581567808678384295488384,244591987909753947908883960213991238627,4745360390659981879503892117945199444952802935436867514586249116527607,229802647553950610694411597313807150436875012491899119072947304090818448567288,19310735824332876508031026382449657,3262532058375673269426441249832212008386162849832453921256224679275514,160186172892317053425670564287959542780,229802647553950612502339535660191805901445247085683813095302387353271488588797,1271236784574258957161882170451986490660644575925740850982757383582255500951522055357552765950,45398025917561254358487222800330315495101928329785747042567865297693570738229588303079452137125730279674421029887]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1391454662949153802418687757787438010864360826476904023199299509144628173085895182505727289606336810071833281617799205179845255772229813982791508539758450451265665558505464280239567320686802693982916109989281584482835862566025218010042731124871675053531170978769705830312953312495081773584502793735615806243959205772209499022133942399933712354502004206280107610267942745016552505540712795273635185959309465928548411850264516349831196754923722499653284778517650565086735433032611004552489682998187933383167477423568399656762321689057993505742389398347081395713099822832490285446864724598307053997035190598339950412102960711007465678445397706601328602950593421193512642397722472878858189838588351101439022885676838570346930804320203938613871923471032542761522898410719866516842623036367314151772266707722835060225493485799349735828968692386618781804428327736082331411587535381860237991355225400593831246407322628002387115157869556950454942872639007268458558087865401251482009449912992475406665411404866997352037180267755852589468126960913228030107456893541591546721360392169660153700852020231616701107632510372341738617840348625185365970146163683910132151995491980612757963312120628796227586279813292682129127084661083574347541030422386413305905733686480102677584400095949992823898206737251238148549878848865974168731597711772747457321056190247213949231580596360861719531145981778840076257283864918733564716175887761306650981813180960694904921780795901344287283952916453382403110738657319622318375875804174987189722881998204533438014615299031675465584248794917542404483274655479043320464563023859641374578200437526205468802877973934663806791758445234264755861225289637485436019306986801672108275519111053692014892052987910149454930041061373239599203946066163413486389604920331625908870479695438801603636369565768217418893500480731210140750521824903069190433643645175756645840182885871843213827260403649988446114045355994209310405437639347695410611994835938646209072970343770799416976120138467496142445152068933949514776143398959654229780029449362100157042664261399157067982650189708857746896465491479601501044218582772754129346202907573251762949875823716312500507252818077000779859614684865370884610077028290225757750590616826483387678922216078345299806032627688723660288125712165664841230511985242944693742210326459369882837824733086321136444073728725358817785077863247495851165189986801315358764661386082516752628264125114695501116708118764138723569543961589048243886306551449115106142135186810367454416312227618332698761469159788526602479800751471418475139445520841077121786904040626819770072253416751883120000788976002456757195908712874747200258013772694439833344739857776564159349585582102064965247395547461448204854830926558491441611204414816153316778092547120170689607268193276882113046372317062050414212892835675925946432395775085742307391655788340123492829559469970107695239556937041486506)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [425224656981961512465920008792724968738182448073154607934755389704868151438338,111665456070731646858491465434858564689,85311256487791242256958576560887179931582667963482450997507312571072365289631141963200585279935196322,1882543288761963402808619805194708176378880102334530187755689900201660502836882708,368627774994885442899545465612164510909952000708018737192641309991,69453588567981377485982212883948993000847642184022932783122713082060446596827397472405767497107746189,1034939117892725403454732052722792581156811957236224600571251433905720258756530461251645582829,69453588567981377485982212883948993000845030811609323590032185504505989627022073446096547341702114813,2053459594011861383243926709142563687310723574219160603356192464069995030743621452288334769663]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 22088722172324298723749375387798975255660386403292105452455582558724342654639897727171028021710900029806733339601903352100582916457699436632749268826728282835636995511880742761451514883978515119890351378026417499081080112450407901333083879496814526699416727583235223588017172684817119298247984020683451885600756962993081405188757692486235812173285231962767062596002041269986682312371530733309067843203469391725479044485450827958865750688139267142355920863580970845895733764916264587869589405553469623690581990479393639183164305218362004445671426017658046912447634901307956135471894675987764978201971819090203820530169070731179789865514556816637264248533179649143751085411851225233345109958342475621358912588343422755701050931772469267208644118027367565612045278530246622303316789343075643745940401151346494470305511122090584209464533977799622518823578496313935423592488069901499482243023651919015262813622087337073969306195505881896736666626462030408098287918789142011467031682012142190520503148236540128266186326133078589526152269548347888152594277403350731875861929636998610798380677579058195339348888274280869998321055462643809807793119243696038826773630753660872251709470214375231597202615193768172874316999338202407365394042630813466465401543533393360423832464217158437766659315959888106693709476105709300620992792327927227990210140993652378367147773204768763725745814145953631762710786527607285454747198297452908921341888424404113017923881219219546070407033572939415075653856765605953989808505897237079807948535568871286437930958631239908428569904373407326003687530488524312518429760538596802874720066527105979876196012544753874076709482139477534536716131934233433135192545592836409592183314977821405402988136631929033361800945085094325478105128266000805789453984641907807863887628432454381558135568514999198064677007315908108477081762386649564506819967224513073686636217786330563235692326671710896677571090287066906798640671375811245628996737916239709211459391531356325487480316665265203627779049519900704802762130002359502859697133267150420534114461277006275212362997873462001902993652178018971800733644089256151413503841079926191804243263748258599400878175894211074991693985072865547330773981392981557847055668700415257734813743570000257513841215361782637587211163554340599221713160980444476758945993780796316571034571604594044090019392040161660383087215150498187053264947786095087009081970968895421632613396843131311219881622986350875088721062798399928087602860230857593174312660839065858164779645572145510125113657613080356199077852473365328709901751889074723444433498255252057450801249359963768381098914417367586988132836547937089209132543497144660117789760086500337118781123916737543873070403460579836156365830226036551541878520649676373364792015200949629127260866824105509871424291505539409198665769707938)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [229802647553950610694411597313807150436875012491978359324719764574703739580026,459577906201186945491123891893258346597290713016159720638506931703644152934011,229802647553950610694411597313807150436875013546921150242777985717139824291636,1860286776218032492389757073448092667676821978773894039366027614834385692200644413,1882543289424571575942251733172373607754570104417663982347191114397987125374070697,4660951431708034627252241587020387862358310448264203897627799975482224186935280298960564198540337128314875868,103123193531388249286685886407824385599351147826920806377214647345298577548728098405989288472482486653950022925584235337616600898682619487451599492722687]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 485449994585544953164581581789921322324638891882798901072150315650939144554889526779391452417005455593643779533404476989561620980804475875461839711599942828884227795914909061462344030275858109484004092565928726459754054611170937223759124970123260592669404327829271542385772931687906369589341845028783550369149232924894371113984141928255654263431924475827938741579869607968140905253258447253612794682371279953573213417395164744977441293568683319956059582094111816514765738112199804822598860140218363553963592183131225697331459753829299347257270059701531086467272692196529299161660365278812683338482763627574696390278694602050135271449996104525256545507257256204043156231929194770764614699487269686107498971921610697987793031361112762039773700977146915811150212664539891621799734574639711257665508750334506523696187508748397114043038298629295036754355953086835357717294815053883100520077471227727173675508238710533520359949046315151067260012139926003442873146514704167120230581546098774977278998097418864816063917927158141373915079689807330348700987922556170300943224503114799765591420090497266413540209217811700985028622059933792027684830441527698171118077728362604994736143652912587564752318881619720912624938189016584910622476594645372894693510774382024110162970428807193784503930616897085279288029809483615396253426514328868563065841859964771018287386567025656838875526097281834380085833651695372508374074856579040386267234287570390092995930190750552284683037366339474529876678438634068937385293842312086159294711982900992605708598833863962382016655378623349979860313031169863549505074351962353976893287789373162183732898138312479552077816555873631111239374916043294313426418603283179445632460326393486248496250008090371884579364955741422970831783392302329585585789326802981965797542692538208667835968006763948766675989089469802378743880755852187894034977942213200678848663007481166299430956582668164826489956233192728534204028454706774328773714122128136937498596311836283512862876934985083796076982931150722135269819747897168501187203598399355338781883726705204596043099371704773494445700609293972235564914427313963828329488806400211941489217449744506755095481201804361175739946821649042226408605966239691606458478393569185716672274937029110004733435578842869195762788362398592412448127528323779113152345257800945637543030721383374471173531077523511243908498651931301252676353994821046476392094560527627631713466380116682278643509019207870466316960976002162243593598656908963086446498109398442565561776571250815087294897345378465223533507531596963515254712821479471827505182471076028732720712651337067831356095519093142271154509067324764274184163366110394681087207157956402791110205923979973081274515715203603044195926654928037292461150201145984941)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [28052081000238111657032665687720599418563844298327527707879761227368477081]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 410 s16 12288 (Replay.Compact.unpack 410 12288 11171098265463880791550337524245962888229397337621063904343425409342591413967736583595950217052128818595102701937950628401922378846382069920555666558808014185066223002660696401288295745819824681600673807055466140848106759931090794156412889276670819999051443723897962167133605052652168640321761075912448425375905553752202696615360899549020963489641320511548827640834818586759997436307847810662134058415694735259514656163415086689516411876915095053770731741307003189487700984244287166600634685031107425572017382489089171556742426081201782599578481832597556949520674592818440585379142862349764432642490708329270179471017875605832884546618884572458332337604000330012846306535548091820880197430060920515406430434842424115252201147633277005429712203219205561071050251134583211952577333479435739494161035619730069470106350458567037288457559131031381156588545661263418721252306270074656688255929937796778728660822244582617873241931962886223370139700836752711461507624743674862243634383727856071511086786541827200009850889182142151993902939393087147887083660542144600002721770712236527400928108421746526797541611406884731604795528131124436077341847977722924504391266554135251479505781365350607670716043718238569903132575065393855270356663725653733431053586274788777572876213813368004638637936876901465981770974305779065239211353925112652381032837324858278807697490360644042347486031721873156000493598728381271445588494854437755662992265423334072584400882633389817743180716378556056241604849297476333654137662684905947295445036665716245451921647961714508265404111837768066649216002007173571603066385763427314308667059104120367931853278666885723189819623910905066857340843484209684060736005396144965255139377268398431756442969684152489291292858460797371154155508436556524817007601007644083509680776049408787774616341711562427709508246041578165131953811581194681950140294001445285225549482532760569755903163259105137170240176117652366465613587669285013553655761956533114456457575563243246929986175152793269902204853299819943412452574067723192832721144420979816118417304978111916074237091727655980700915321476210450340054212225181649036368071102502953512906595694335129040226118031845888575109818506080)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525340634699967235110032519531948987984573345588231472450535763554336776 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))) 12697
  rw [show get s17 12697 = 32566525340634699967235110032519531948987984573345588231472450535763554336776 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525340634699967235110032519531948987984573345588231472450535763554336776)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = true)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = false)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525340634699967235110032519531948987984573345588231472450535763554336776 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525340634699967235110032519531948987984573345588231472450535763554336776 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=65 ∨ z.val=99 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=168 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b32,b49,b61,b63,b65,b76,b77,b84,b86,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7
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
  have b84 : total t p u 84 = false := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b32 b49 b61 b63 b65 b76 b77 b84 b86 b112 b113 b125 b127

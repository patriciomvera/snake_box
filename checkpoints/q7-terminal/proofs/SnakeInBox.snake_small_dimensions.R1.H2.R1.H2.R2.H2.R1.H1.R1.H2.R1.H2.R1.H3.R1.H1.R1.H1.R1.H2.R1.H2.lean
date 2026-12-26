import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 72020360470531)) (.fork (leaf 72022507954179) (leaf 72018749874179))) (.fork (.fork (leaf 72020360486915) (leaf 72022507970563)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4235779))))) (.fork (.fork (.fork (leaf 4243715) (leaf 4276483)) (.fork (leaf 4301323) (leaf 4309251))) (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 12644987756547))))) (.fork (.fork (.fork (leaf 21441080778755) (leaf 12645390409731)) (.fork (leaf 21442020302851) (leaf 648721082183211673325238550535))) (.fork (.fork (leaf 4342023) (leaf 22541666164743)) (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40134925950981)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 18] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 18] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 18] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40134926082057) (leaf 653673446876986924340606976004)) (.fork (leaf 4227337) (leaf 14844279480323))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 663578176264681548157429039108) (leaf 4227341))))) (.fork (.fork (.fork (leaf 4243725) (leaf 4292877)) (.fork (leaf 43433863536647) (leaf 668530539777937239348428750854))) (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 45631544647683) (leaf 29139004497941)) (.fork (leaf 683387635040142859982180859908) (leaf 4227349))) (.fork (.fork (leaf 4276501) (leaf 4325653)) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 47832446984199)) (.fork (leaf 65426780774423) (.fork (leaf 18143619768341) (leaf 48929945346057)))) (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (leaf 4325657))) (.fork (.fork (leaf 4342041) (leaf 85216110813211)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (leaf 4374811))) (.fork (.fork (leaf 15944730714125) (leaf 703197093815532109814848192524)) (.fork (leaf 4292893) (.fork (leaf 17044242358287) (leaf 35736342749209)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35736342732825) (leaf 54428308889603)) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (.fork (leaf 54429248413699) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))))) (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 29140078338053) (leaf 723006552590849306451524206596))) (.fork (.fork (leaf 723006552590849304252500951044) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4358437) (leaf 4374821)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 26, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 26, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 2, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 22, 26, 2, 50, 82] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 26, 2, 50, 82] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (.fork (leaf 727958917284660587363893002246) (leaf 4358439)) (.fork (leaf 22542605918217) (.fork (leaf 57727112241189) (leaf 57727112241161))))) (.fork (.fork (.fork (leaf 92915779313703) (leaf 92915779313701)) (.fork (leaf 92915779379241) (leaf 92915779313673))) (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 52, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 52, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [24, 52, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 732891937394506634678946267144) (leaf 4260137)) (.fork (leaf 4309289) (leaf 4358441))) (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 742816011366238556284191539212) (.fork (leaf 742816011366238554634722770956) (leaf 742816011366238556284191588364))))) (.fork (.fork (.fork (leaf 742816011366184511439194325004) (leaf 742816011366238556284191588388)) (.fork (leaf 742816009595297080363077369868) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4292909) (leaf 4358445)) (.fork (leaf 25841409253391) (.fork (leaf 34637770743823) (leaf 747768376060085868192602570766)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 30, 6, 54, 86] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 30, 6, 54, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 86] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (leaf 4210991))) (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 4309295) (.fork (leaf 4358447) (leaf 35737416622125))))) (.fork (.fork (.fork (leaf 35737416622121) (leaf 35737416605737)) (.fork (leaf 757673105447744465411428859922) (leaf 4210995))) (.fork (.fork (leaf 4243763) (leaf 4325683)) (.fork (leaf 4358451) (.fork (leaf 64325524299827) (leaf 29140480991253)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 17, 9, 57, 89] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 18, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64324987412517) (leaf 64324987412501)) (.fork (leaf 64324987297813) (leaf 762625470141591779518863147028))) (.fork (.fork (leaf 762625468075538427215415115796) (leaf 4358453)) (.fork (leaf 65425170161687) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886))))) (.fork (.fork (.fork (leaf 767577834835439091427274276902) (leaf 767577832769376733023948816406)) (.fork (leaf 4210999) (leaf 4260151))) (.fork (.fork (leaf 4276535) (leaf 4325687)) (.fork (leaf 4358455) (.fork (leaf 4374839) (leaf 35737953558581)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 18, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 11, 59] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (leaf 35737953542185))) (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 33539064487963))))) (.fork (.fork (.fork (leaf 32439015923739) (leaf 67623924949019)) (.fork (leaf 67623924883483) (leaf 35738221977645))) (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 35738356244527) (leaf 69823350956091)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [30, 25, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 69823350956087)) (.fork (leaf 69823350956079) (leaf 106107234672701))) (.fork (.fork (leaf 106107234672689) (leaf 106107234672673)) (.fork (leaf 106111529656383) (.fork (leaf 106107234656313) (leaf 106107234656305))))) (.fork (.fork (.fork (leaf 106107234656289) (leaf 106111529656381)) (.fork (leaf 106107234623537) (.fork (leaf 106107234623521) (leaf 106111529656377)))) (.fork (.fork (leaf 106107234557985) (leaf 106111529656369)) (.fork (leaf 106111529656353) (.fork (leaf 792320313167227029817276104736) (leaf 4260161)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 24, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 64, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 24, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 16, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 64, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 24, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 64, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [24, 16, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [24, 64, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4399639)) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 802244386511814693860875452420) (.fork (leaf 4227397) (leaf 4276549))))) (.fork (.fork (.fork (leaf 4391237) (leaf 47834058006599)) (.fork (leaf 43435608825863) (leaf 47834057990151))) (.fork (.fork (leaf 44535523123271) (leaf 57729259986953)) (.fork (leaf 110507965620295) (.fork (leaf 110505818120201) (leaf 110507965685833)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 4, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110506355007497) (leaf 110507965751369)) (.fork (leaf 110506891878409) (leaf 812149115899509319876720754696))) (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 66527500640329) (leaf 4276553))))) (.fork (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4309323)) (.fork (leaf 52232238784527) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209390692394298373619726) (.fork (leaf 4211023) (leaf 4260175)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [40, 4, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [40, 47, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309327) (leaf 836910939368709852820780105746)) (.fork (leaf 4243795) (leaf 846815668756404478836625424406))) (.fork (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 66528440164439) (leaf 4211031))))) (.fork (.fork (.fork (leaf 4260183) (leaf 4325719)) (.fork (leaf 4342103) (leaf 4391255))) (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426882073) (.fork (leaf 66526426767385) (leaf 67626206978075)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 52232909840411) (leaf 67626341195803)) (.fork (leaf 50033349713947) (leaf 67626072694811))) (.fork (.fork (leaf 67626072629275) (leaf 69825364451415)) (.fork (leaf 69825364451407) (.fork (leaf 69825364418639) (leaf 69825364418591))))) (.fork (.fork (.fork (leaf 866625127531766708720460546078) (leaf 4260191)) (.fork (leaf 4366867) (.fork (leaf 124802288148579) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4391267)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 64328477483107) (leaf 64328745918563)) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (.fork (leaf 57731273482311) (leaf 65428391780451)) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 66527500738633))))) (.fork (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66527500509225) (leaf 891386950115555052973120356392))) (.fork (.fork (leaf 4309353) (leaf 59930565173291)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 36, 20, 116] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 58830516477995) (leaf 69826438324303)) (.fork (leaf 69826438324271) (leaf 61030076637231))) (.fork (.fork (leaf 69826438291535) (leaf 69826438291503)) (.fork (leaf 69826438094895) (.fork (leaf 4334095) (leaf 67627817787491))))) (.fork (.fork (.fork (leaf 64329148555315) (leaf 67627952005219)) (.fork (leaf 67627683438643) (leaf 63228563054643))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159669)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867061) (leaf 921101138131064978430174593076)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [49, 41, 25] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358517) (leaf 69827109511283)) (.fork (leaf 66528440377431) (leaf 66528440377399))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440148023) (.fork (leaf 69826975260727) (leaf 69826975162423))))) (.fork (.fork (.fork (leaf 69826975031351) (leaf 66528440393833)) (.fork (leaf 66528440393817) (leaf 70926621139049))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (leaf 4276601))) (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 69827377979507) (leaf 69827377979499))))) (.fork (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 137997233135739) (.fork (leaf 137997098901619) (leaf 137997098901611)))) (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 137997233119347)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827243630683) (leaf 69827243630651)) (.fork (leaf 137997233119339) (leaf 137997233119323))) (.fork (.fork (leaf 137997233119291) (leaf 940910596906454227163330347068)) (.fork (leaf 4268551) (.fork (leaf 4391293) (leaf 945862961526514563876414799934))))) (.fork (.fork (.fork (leaf 4211071) (leaf 4235779)) (.fork (leaf 4260223) (leaf 4292991))) (.fork (.fork (leaf 4325759) (leaf 4358527)) (.fork (leaf 70927023841345) (.fork (leaf 70927023808577) (leaf 70926889590849)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 74225961426947) (leaf 89619124215811)) (.fork (leaf 107211310260227) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4571523) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 81, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 97, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 74] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 82] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 82] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 78624276406403)) (.fork (leaf 83022322917507) (leaf 91818415939715))) (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))))) (.fork (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 110510650499207) (leaf 92919001325703))) (.fork (.fork (leaf 110511187370119) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 980510172677204124230803816460)) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 70 [69, 66, 78, 86, 102, 6] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912857825423) (leaf 131405532487823)) (.fork (leaf 4407695) (leaf 4456847))) (.fork (.fork (leaf 4489615) (leaf 4538767)) (.fork (leaf 79724190736521) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))))) (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 4424081) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 99516071190661)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 1000319631452557347465475424276) (leaf 119311307055253))) (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4571541) (.fork (leaf 118207768879239) (leaf 1005271996146404660473263865878))))) (.fork (.fork (.fork (leaf 1005262323854377006304043515926) (leaf 119311441272983)) (.fork (leaf 4407703) (leaf 4456855))) (.fork (.fork (leaf 4473239) (leaf 4522391)) (.fork (leaf 4538775) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096))) (.fork (.fork (leaf 4473241) (leaf 87421711769627)) (.fork (leaf 102815008776219) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4571547) (leaf 86322065875085))) (.fork (.fork (leaf 121506572230805) (leaf 121506572230797)) (.fork (leaf 87421577519247) (.fork (leaf 122606218076311) (leaf 122606218076303)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1025081454921766890906921844766) (leaf 106113677910161)) (.fork (leaf 123708011454623) (leaf 123708011454621))) (.fork (.fork (leaf 106113677861009) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 99517413531813) (.fork (leaf 99517145063557) (leaf 1039938548413040041170150916132)))) (.fork (.fork (leaf 4440485) (leaf 96218610196615)) (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 1044890913106860332580175134758) (leaf 4407719)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 90, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 82 [81, 86, 90, 66, 114, 18] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4555175)) (.fork (leaf 128104447402121) (leaf 128104447402025))) (.fork (.fork (leaf 92919806631977) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277505555235159850156072) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (leaf 1049843277800734667185996464264) (leaf 4424105)) (.fork (leaf 4456873) (leaf 4473257))) (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (.fork (leaf 102816082665643) (leaf 95119232770189)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 116, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 68, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 70] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130304812884139) (leaf 130303739076749)) (.fork (leaf 130303738880045) (leaf 1059748007188411278802929418284))) (.fork (.fork (leaf 4424109) (leaf 131403384938639)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))))) (.fork (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4456879) (.fork (leaf 4555183) (leaf 106114751783085)))) (.fork (.fork (leaf 106114751783081) (leaf 106114751783057)) (.fork (leaf 132504104607919) (.fork (leaf 106114751766697) (leaf 106114751766673)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 118] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 96, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132504104607917) (leaf 106114751733905)) (.fork (leaf 132504104607913) (leaf 132504104607889))) (.fork (.fork (leaf 102816619602099) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))))) (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (.fork (leaf 136902151184565) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 106115557187765)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [84, 96, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [84, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [96, 72, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106115557187757) (leaf 106115557138605)) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 1099366924185760434108920725564) (.fork (leaf 4555197) (leaf 106115691405487))))) (.fork (.fork (.fork (leaf 140200686117051) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 141300197744705)))) (.fork (.fork (leaf 106115557105729) (leaf 141300197728321)) (.fork (leaf 106115288670273) (.fork (leaf 106115288539201) (leaf 141300197695553)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86, 78, 126, 30] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 29 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 128, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 88, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 128, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 88, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 128, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106114751668289) (leaf 141300197630017)) (.fork (leaf 141300197498945) (leaf 1109271653573455062324326301856))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (leaf 117111478853765))) (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 119311307448517)) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4587973)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [88, 80, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [88, 128, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 118211393167559) (leaf 118210990497927)) (.fork (leaf 1124119076801887445271303995462) (leaf 119311441666247))) (.fork (.fork (leaf 4407751) (leaf 4473287)) (.fork (leaf 4506055) (.fork (leaf 4587975) (leaf 1129071441495734758279226654792))))) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 1129071441495734758279361364104) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 68] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4587977)) (.fork (leaf 122609439662223) (leaf 131405532684431))) (.fork (.fork (leaf 131406606491791) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 123710025113807) (leaf 132507191877839))))) (.fork (.fork (.fork (leaf 4456911) (leaf 123709085573321)) (.fork (leaf 132505178595529) (leaf 114912858284177))) (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 132506252353737) (leaf 123709085524113)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 133605092925651) (leaf 117112149942421))) (.fork (.fork (leaf 134705007206597) (leaf 121510330671253)) (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 123709890961621) (leaf 136905641107669))))) (.fork (.fork (.fork (leaf 4440533) (leaf 122609976631495)) (.fork (leaf 122609976631447) (.fork (leaf 135804653068487) (leaf 122609976533143)))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)) (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 123710025179351) (leaf 136905775325399)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407767) (leaf 123709622509781)) (.fork (leaf 119311441764553) (leaf 119311441764505))) (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 123709622493385))))) (.fork (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 122610379350171) (leaf 123709890978005)) (.fork (leaf 139103322218715) (leaf 139103322218709))) (.fork (.fork (leaf 123709890928797) (leaf 139103322218653)) (.fork (leaf 1178595087880760525202285363292) (.fork (leaf 4489693) (leaf 123710025195735))))) (.fork (.fork (.fork (leaf 140202833862875) (leaf 123710025162959)) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (.fork (leaf 140202833862863) (leaf 123710025097375)) (.fork (leaf 140202833862815) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456927) (leaf 4489695)) (.fork (leaf 4522463) (leaf 123710025212121))) (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400))))) (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4456929) (leaf 4489697))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 127008962797667)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (leaf 4440547))) (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 128108474425541) (leaf 134706081079523))))) (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 125909316706469) (leaf 131407277777123)))) (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 136905372803303)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 82] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 98, 82] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (.fork (leaf 136904835899593) (leaf 136905372803273)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))))) (.fork (.fork (.fork (leaf 131407546245347) (leaf 138004616012003)) (.fork (leaf 130307900334251) (leaf 138004750229731))) (.fork (.fork (leaf 139104396091627) (leaf 139104396091621)) (.fork (leaf 139104396091565) (.fork (leaf 139104127590573) (leaf 1218209169728260570747894071404)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 119, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 118 [117, 114, 126, 102, 86, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440557) (leaf 4489709)) (.fork (leaf 4588013) (leaf 140203907735787))) (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058063) (.fork (leaf 140203907735759) (leaf 140203907735727))))) (.fork (.fork (.fork (leaf 132507191861423) (leaf 131407143362735)) (.fork (leaf 1223161534422098876556561989742) (leaf 4407791))) (.fork (.fork (leaf 132507192107241) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (leaf 4456945))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017))))) (.fork (.fork (.fork (leaf 135806129692899) (leaf 138005018599603)) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (.fork (leaf 139104664576181) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641074869)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104664461525) (leaf 139104664461493)) (.fork (leaf 140204444672243) (leaf 136905775538391))) (.fork (.fork (leaf 140204444672231) (leaf 136905775440087)) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))))) (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 140204713140467)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204713140443) (leaf 140204713140411)) (.fork (leaf 140204713140347) (leaf 139105067229307))) (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (.fork (leaf 140204578857179) (leaf 140204578857147))))) (.fork (.fork (.fork (leaf 140204578857083) (leaf 140204578791643)) (.fork (leaf 140204578791611) (leaf 140204578791547))) (.fork (.fork (leaf 140204578660475) (leaf 140204578398331)) (.fork (leaf 139105067180253) (.fork (leaf 139104664527069) (leaf 1257824460501553204927940493436)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [122, 118, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 140204578824415) (leaf 140204310388959))) (.fork (.fork (leaf 4432411) (leaf 141304358969537)) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833)))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1253401) (leaf 1286173))) (.fork (.fork (leaf 1302559) (leaf 1318945)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1433647))))) (.fork (.fork (.fork (leaf 1466419) (leaf 1482805)) (.fork (leaf 1499191) (leaf 1548349))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 11 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 24 (by decide)),(Wedge.Fifth.gone h fit 25 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 26 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 38 (by decide)),⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 1777753)) (.fork (leaf 1810525) (leaf 1826911))) (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1990771))))) (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2089087)))) (.fork (.fork (leaf 110512260587561) (leaf 138000051691561)) (.fork (leaf 138002199175241) (.fork (leaf 9664815120) (leaf 10200743947)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 42 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 19 35 (by decide)),(uniqueC h sub rfl (by decide) 19 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 35 60 (by decide)),⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 13690830859)) (.fork (leaf 13691347020) (leaf 13825064971))) (.fork (.fork (leaf 13825564750) (leaf 14362001419)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 17046683659))))) (.fork (.fork (.fork (leaf 83572547584016) (leaf 95667175669776)) (.fork (leaf 112159850332176) (leaf 138548129792016))) (.fork (.fork (leaf 10200743955) (leaf 13690830867)) (.fork (leaf 13691412556) (.fork (leaf 13825064979) (leaf 16107044883)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 0 37 0 (by decide))⟩,⟨(jointC h 4 1 37 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 0 42 0 (by decide))⟩,⟨(jointC h 4 0 55 0 (by decide)),⟨(jointC h 4 1 55 0 (by decide)),(jointC h 4 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 22 0 (by decide))⟩,⟨(jointC h 7 0 37 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 8 0 11 0 (by decide)),(jointC h 8 0 37 0 (by decide))⟩,⟨(jointC h 8 1 37 0 (by decide)),⟨(jointC h 8 0 38 0 (by decide)),(jointC h 8 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (leaf 95667712540696))) (.fork (.fork (leaf 98966247473176) (leaf 13087473688)) (.fork (leaf 112160387203096) (.fork (leaf 113259898847256) (leaf 116558433779736))))) (.fork (.fork (.fork (leaf 117657945423896) (leaf 131951596797976)) (.fork (leaf 138548666662936) (leaf 139648178307096))) (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11678277678) (.fork (leaf 12080930868) (leaf 13690830883)))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 16 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩,⟨(jointC h 11 0 19 0 (by decide)),(jointC h 11 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 25 0 (by decide)),(jointC h 11 0 32 1 (by decide))⟩,⟨(jointC h 11 0 37 0 (by decide)),⟨(jointC h 11 0 38 0 (by decide)),(jointC h 11 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 11 0 42 0 (by decide)),(jointC h 11 0 55 0 (by decide))⟩,⟨(jointC h 11 0 61 0 (by decide)),(jointC h 11 0 62 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 19 0 (by decide)),(jointC h 16 1 19 0 (by decide))⟩,⟨(jointC h 16 1 22 0 (by decide)),⟨(jointC h 16 1 25 0 (by decide)),(jointC h 16 0 37 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 13825761358) (leaf 14228414548))) (.fork (.fork (leaf 14362632278) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 16644333688) (leaf 16912769148))))) (.fork (.fork (.fork (leaf 17046986878) (leaf 112161460944936)) (.fork (leaf 116559507521576) (leaf 136350717116456))) (.fork (.fork (leaf 112161729380396) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 112161863598126) (leaf 113261375242286)))))) :=
  ⟨⟨⟨⟨(jointC h 16 1 37 0 (by decide)),(jointC h 16 0 38 0 (by decide))⟩,⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 1 41 0 (by decide))⟩⟩,⟨⟨(jointC h 16 1 42 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩,⟨(jointC h 16 1 55 0 (by decide)),⟨(jointC h 16 1 59 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 62 0 (by decide)),(jointC h 19 0 37 0 (by decide))⟩,⟨(jointC h 19 0 41 0 (by decide)),(jointC h 19 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 21 0 37 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩,⟨(jointC h 22 0 32 1 (by decide)),⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 131953073193006) (leaf 136351119769646))) (.fork (.fork (leaf 138550143057966) (leaf 13087703092)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 116560312827956))))) (.fork (.fork (.fork (leaf 117659824472116) (leaf 131953475846196)) (.fork (leaf 136351522422836) (.fork (leaf 138550545711156) (leaf 139650057355316)))) (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 13826023502) (leaf 14228676692)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩,⟨(jointC h 22 0 55 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩,⟨(jointC h 25 0 37 0 (by decide)),⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩,⟨(jointC h 25 0 59 0 (by decide)),⟨(jointC h 25 0 61 0 (by decide)),(jointC h 25 0 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 37 0 (by decide))⟩,⟨(jointC h 32 1 37 0 (by decide)),⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 1 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14362894422) (leaf 16107724912)) (.fork (leaf 16644595832) (leaf 16913031292))) (.fork (.fork (leaf 17046683715) (leaf 112163608428616)) (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 117661435084876))))) (.fork (.fork (.fork (leaf 131955086458956) (leaf 136353133035596)) (.fork (leaf 138552156323916) (leaf 139651667968076))) (.fork (.fork (leaf 116562057658446) (leaf 117661569302606)) (.fork (leaf 131955220676686) (.fork (leaf 138552290541646) (leaf 139651802185806)))))) :=
  ⟨⟨⟨⟨(jointC h 32 1 42 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩,⟨(jointC h 32 1 59 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩⟩,⟨⟨(jointC h 32 0 62 0 (by decide)),(jointC h 35 0 37 0 (by decide))⟩,⟨(jointC h 37 0 38 0 (by decide)),⟨(jointC h 37 0 41 0 (by decide)),(jointC h 37 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 37 0 55 0 (by decide)),(jointC h 37 0 59 0 (by decide))⟩,⟨(jointC h 37 0 61 0 (by decide)),(jointC h 37 0 62 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 42 0 (by decide))⟩,⟨(jointC h 38 0 55 0 (by decide)),⟨(jointC h 38 0 61 0 (by decide)),(jointC h 38 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117661971955796) (leaf 131955623329876)) (.fork (leaf 136353669906516) (leaf 138552693194836))) (.fork (.fork (leaf 131955757547606) (leaf 138552827412566)) (.fork (leaf 139652339056726) (.fork (leaf 136355548954736) (leaf 138554572243056))))) (.fork (.fork (.fork (leaf 139654889193596) (leaf 2301963)) (.fork (leaf 2465803) (.fork (leaf 2482187) (leaf 2547723)))) (.fork (.fork (leaf 2744331) (leaf 2809867)) (.fork (leaf 3088395) (.fork (leaf 3137547) (leaf 3285131)))))) :=
  ⟨⟨⟨⟨(jointC h 41 0 42 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩,⟨(jointC h 41 0 59 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 42 0 55 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩,⟨(jointC h 42 0 62 0 (by decide)),⟨(jointC h 55 0 59 0 (by decide)),(jointC h 55 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 61 0 62 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩,⟨(endpointC h 4 0 21 0 (by decide)),⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 26 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 38 0 (by decide)),(endpointC h 4 0 42 0 (by decide))⟩,⟨(endpointC h 4 0 59 0 (by decide)),⟨(endpointC h 4 0 62 0 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3481739) (leaf 3580043)) (.fork (leaf 3678347) (leaf 3743883))) (.fork (.fork (leaf 3793035) (leaf 3940363)) (.fork (leaf 3940491) (.fork (leaf 4071563) (leaf 4137099))))) (.fork (.fork (.fork (leaf 32280543248) (leaf 33891155984)) (.fork (leaf 2301971) (leaf 2465811))) (.fork (.fork (leaf 2482195) (leaf 2547731)) (.fork (leaf 2744339) (.fork (leaf 2809875) (leaf 3088403)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩,⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 38 1 (by decide)),(endpointC h 4 0 47 1 (by decide))⟩,⟨(endpointC h 4 1 47 1 (by decide)),⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 59 1 (by decide))⟩,⟨(endpointC h 8 0 11 0 (by decide)),(endpointC h 8 0 21 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 0 22 0 (by decide)),(endpointC h 8 0 26 0 (by decide))⟩,⟨(endpointC h 8 0 38 0 (by decide)),⟨(endpointC h 8 0 42 0 (by decide)),(endpointC h 8 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3137555) (leaf 3285139)) (.fork (leaf 3481747) (leaf 3940371))) (.fork (.fork (leaf 19932577816) (leaf 20335231000)) (.fork (leaf 20872101912) (.fork (leaf 25301286936) (leaf 25703940120))))) (.fork (.fork (.fork (leaf 28522512408) (leaf 32280608792)) (.fork (leaf 33354350616) (.fork (leaf 2301987) (leaf 2433059)))) (.fork (.fork (leaf 2465827) (leaf 2482211)) (.fork (leaf 2482339) (.fork (leaf 2547747) (leaf 2629667)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 0 62 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩,⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 8 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 11 0 19 0 (by decide)),(endpointC h 11 0 22 0 (by decide))⟩,⟨(endpointC h 11 0 26 0 (by decide)),⟨(endpointC h 11 0 59 0 (by decide)),(endpointC h 11 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 19 1 (by decide)),(endpointC h 11 0 47 1 (by decide))⟩,⟨(endpointC h 11 0 55 1 (by decide)),⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 21 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩,⟨(endpointC h 16 1 22 0 (by decide)),⟨(endpointC h 16 0 26 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2744355) (leaf 2809891)) (.fork (leaf 3088419) (leaf 3088547))) (.fork (.fork (leaf 3137571) (leaf 3285155)) (.fork (leaf 3350691) (.fork (leaf 3481763) (leaf 3530915))))) (.fork (.fork (.fork (leaf 3580067) (leaf 3678371)) (.fork (leaf 3743907) (leaf 3793059))) (.fork (.fork (leaf 3940387) (leaf 3940515)) (.fork (leaf 4071587) (.fork (leaf 4137123) (leaf 25301418024)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 38 0 (by decide)),(endpointC h 16 0 42 0 (by decide))⟩,⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 1 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 62 0 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩,⟨(endpointC h 16 1 11 1 (by decide)),⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩,⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 1 38 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 47 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩,⟨(endpointC h 16 1 55 1 (by decide)),⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 19 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912030760) (leaf 32280739880)) (.fork (leaf 33354481704) (leaf 25301450796))) (.fork (.fork (leaf 18859016238) (leaf 20201193518)) (.fork (leaf 20872282158) (.fork (leaf 23019765806) (leaf 25301467182))))) (.fork (.fork (.fork (leaf 25569902638) (leaf 30670176302)) (.fork (leaf 32280789038) (leaf 33354530862))) (.fork (.fork (leaf 25301516340) (leaf 31475531828)) (.fork (leaf 32280838196) (.fork (leaf 2302019) (leaf 2302147)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 7 1 (by decide)),(endpointC h 19 0 47 1 (by decide))⟩,⟨(endpointC h 19 0 55 1 (by decide)),(endpointC h 21 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 11 0 (by decide)),(endpointC h 22 0 21 0 (by decide))⟩,⟨(endpointC h 22 0 26 0 (by decide)),⟨(endpointC h 22 0 42 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 35 1 (by decide))⟩,⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 41 1 (by decide))⟩,⟨(endpointC h 25 0 47 1 (by decide)),⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 1 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2465859) (leaf 2482243)) (.fork (leaf 2547779) (leaf 2547907))) (.fork (.fork (leaf 2695235) (leaf 2744387)) (.fork (leaf 2809923) (.fork (leaf 3088451) (leaf 3088579))))) (.fork (.fork (.fork (leaf 3121347) (leaf 3137603)) (.fork (leaf 3285187) (leaf 3481795))) (.fork (.fork (leaf 3514563) (leaf 3530947)) (.fork (leaf 3580099) (.fork (leaf 3678403) (leaf 3743939)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 21 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩,⟨(endpointC h 32 0 26 0 (by decide)),(endpointC h 32 1 26 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 0 38 0 (by decide))⟩,⟨(endpointC h 32 0 42 0 (by decide)),⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 61 0 (by decide)),(endpointC h 32 0 62 0 (by decide))⟩,⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 21 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩,⟨(endpointC h 32 1 25 1 (by decide)),⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3793091) (leaf 3858627)) (.fork (leaf 3940419) (leaf 3940547))) (.fork (.fork (leaf 4071619) (leaf 4137155)) (.fork (leaf 28522905672) (.fork (leaf 32281002056) (leaf 33354743880))))) (.fork (.fork (.fork (leaf 18859262028) (leaf 19933003852)) (.fork (leaf 20201439308) (.fork (leaf 20335657036) (leaf 20872527948)))) (.fork (.fork (leaf 21543616588) (leaf 22080487500)) (.fork (leaf 22483140684) (.fork (leaf 23020011596) (leaf 25301712972)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 38 1 (by decide)),(endpointC h 32 1 42 1 (by decide))⟩,⟨(endpointC h 32 0 47 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩,⟨(endpointC h 35 0 19 1 (by decide)),⟨(endpointC h 35 0 47 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 11 0 (by decide)),(endpointC h 37 0 19 0 (by decide))⟩,⟨(endpointC h 37 0 21 0 (by decide)),⟨(endpointC h 37 0 22 0 (by decide)),(endpointC h 37 0 26 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 37 0 31 0 (by decide)),(endpointC h 37 0 35 0 (by decide))⟩,⟨(endpointC h 37 0 38 0 (by decide)),⟨(endpointC h 37 0 42 0 (by decide)),(endpointC h 37 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25570148428) (leaf 25704366156)) (.fork (leaf 26912325708) (leaf 27449196620))) (.fork (.fork (leaf 28522938444) (leaf 28925591628)) (.fork (leaf 29328244812) (.fork (leaf 30670422092) (leaf 32281034828))))) (.fork (.fork (.fork (leaf 33354776652) (leaf 33891647564)) (.fork (leaf 34160083020) (leaf 18859278414))) (.fork (.fork (leaf 20335673422) (leaf 20872544334)) (.fork (leaf 23020027982) (.fork (leaf 25301729358) (leaf 25704382542)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 61 0 (by decide)),(endpointC h 37 0 62 0 (by decide))⟩,⟨(endpointC h 37 0 7 1 (by decide)),(endpointC h 37 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 19 1 (by decide)),(endpointC h 37 0 22 1 (by decide))⟩,⟨(endpointC h 37 0 25 1 (by decide)),⟨(endpointC h 37 0 35 1 (by decide)),(endpointC h 37 0 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 37 0 55 1 (by decide)),(endpointC h 37 0 59 1 (by decide))⟩,⟨(endpointC h 37 0 61 1 (by decide)),(endpointC h 38 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 22 0 (by decide)),(endpointC h 38 0 26 0 (by decide))⟩,⟨(endpointC h 38 0 42 0 (by decide)),⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30670438478) (leaf 31475744846)) (.fork (leaf 32281051214) (leaf 33354793038))) (.fork (.fork (leaf 19933069396) (leaf 20201504852)) (.fork (leaf 20872593492) (.fork (leaf 23020077140) (leaf 25301778516))))) (.fork (.fork (.fork (leaf 25704431700) (leaf 28523003988)) (.fork (leaf 32281100372) (.fork (leaf 33354842196) (leaf 20201521238)))) (.fork (.fork (leaf 20335738966) (leaf 25301794902)) (.fork (leaf 25704448086) (.fork (leaf 26912407638) (leaf 28523020374)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 35 1 (by decide)),(endpointC h 38 0 41 1 (by decide))⟩,⟨(endpointC h 38 0 47 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 21 0 (by decide))⟩,⟨(endpointC h 41 0 26 0 (by decide)),⟨(endpointC h 41 0 42 0 (by decide)),(endpointC h 41 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 62 0 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩,⟨(endpointC h 41 0 47 1 (by decide)),⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 42 0 21 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 22 0 (by decide)),(endpointC h 42 0 59 0 (by decide))⟩,⟨(endpointC h 42 0 62 0 (by decide)),⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30670504022) (leaf 32281116758)) (.fork (leaf 33354858582) (leaf 18859556976))) (.fork (.fork (leaf 20335951984) (leaf 20872822896)) (.fork (leaf 23020306544) (.fork (leaf 25302007920) (leaf 26912620656))))) (.fork (.fork (.fork (leaf 27852144752) (leaf 28523233392)) (.fork (leaf 29328539760) (leaf 30670717040))) (.fork (.fork (leaf 32281329776) (leaf 19933364344)) (.fork (leaf 20201799800) (.fork (leaf 20336017528) (leaf 28523298936)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 35 1 (by decide)),(endpointC h 42 0 47 1 (by decide))⟩,⟨(endpointC h 42 0 55 1 (by decide)),(endpointC h 55 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 22 0 (by decide)),(endpointC h 55 0 26 0 (by decide))⟩,⟨(endpointC h 55 0 42 0 (by decide)),⟨(endpointC h 55 0 59 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 14 1 (by decide)),(endpointC h 55 0 19 1 (by decide))⟩,⟨(endpointC h 55 0 25 1 (by decide)),(endpointC h 55 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 47 1 (by decide)),(endpointC h 59 0 19 0 (by decide))⟩,⟨(endpointC h 59 0 21 0 (by decide)),⟨(endpointC h 59 0 22 0 (by decide)),(endpointC h 59 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28925952120) (leaf 32281395320)) (.fork (leaf 33355137144) (leaf 18859655292))) (.fork (.fork (leaf 20336050300) (leaf 20872921212)) (.fork (leaf 25302106236) (.fork (leaf 25704759420) (leaf 28523331708))))) (.fork (.fork (.fork (leaf 30670815356) (leaf 31476121724)) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828)))) (.fork (.fork (leaf 18859671678) (leaf 20201848958)) (.fork (leaf 25302122622) (.fork (leaf 25570558078) (leaf 33355186302)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 22 1 (by decide)),(endpointC h 59 0 47 1 (by decide))⟩,⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 61 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 26 0 (by decide))⟩,⟨(endpointC h 61 0 59 0 (by decide)),⟨(endpointC h 61 0 62 0 (by decide)),(endpointC h 61 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 35 1 (by decide)),(endpointC h 61 0 41 1 (by decide))⟩,⟨(endpointC h 61 0 47 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 11 0 (by decide)),(endpointC h 62 0 21 0 (by decide))⟩,⟨(endpointC h 62 0 59 0 (by decide)),⟨(endpointC h 62 0 61 0 (by decide)),(endpointC h 62 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 72020360470531)) (.fork (leaf 72022507954179) (leaf 72018749874179))) (.fork (.fork (leaf 72020360486915) (leaf 72022507970563)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4235779))))) (.fork (.fork (.fork (leaf 4243715) (leaf 4276483)) (.fork (leaf 4301323) (leaf 4309251))) (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639)))))) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 12644987756547))))) (.fork (.fork (.fork (leaf 21441080778755) (leaf 12645390409731)) (.fork (leaf 21442020302851) (leaf 648721082183211673325238550535))) (.fork (.fork (leaf 4342023) (leaf 22541666164743)) (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40134925950981))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40134926082057) (leaf 653673446876986924340606976004)) (.fork (leaf 4227337) (leaf 14844279480323))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 663578176264681548157429039108) (leaf 4227341))))) (.fork (.fork (.fork (leaf 4243725) (leaf 4292877)) (.fork (leaf 43433863536647) (leaf 668530539777937239348428750854))) (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))))) (.fork (.fork (.fork (.fork (leaf 45631544647683) (leaf 29139004497941)) (.fork (leaf 683387635040142859982180859908) (leaf 4227349))) (.fork (.fork (leaf 4276501) (leaf 4325653)) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 47832446984199)) (.fork (leaf 65426780774423) (.fork (leaf 18143619768341) (leaf 48929945346057)))) (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (leaf 4325657))) (.fork (.fork (leaf 4342041) (leaf 85216110813211)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (leaf 4374811))) (.fork (.fork (leaf 15944730714125) (leaf 703197093815532109814848192524)) (.fork (leaf 4292893) (.fork (leaf 17044242358287) (leaf 35736342749209)))))) (.fork (.fork (.fork (.fork (leaf 35736342732825) (leaf 54428308889603)) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (.fork (leaf 54429248413699) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))))) (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 29140078338053) (leaf 723006552590849306451524206596))) (.fork (.fork (leaf 723006552590849304252500951044) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4358437) (leaf 4374821))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (.fork (leaf 727958917284660587363893002246) (leaf 4358439)) (.fork (leaf 22542605918217) (.fork (leaf 57727112241189) (leaf 57727112241161))))) (.fork (.fork (.fork (leaf 92915779313703) (leaf 92915779313701)) (.fork (leaf 92915779379241) (leaf 92915779313673))) (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)))))) (.fork (.fork (.fork (.fork (leaf 732891937394506634678946267144) (leaf 4260137)) (.fork (leaf 4309289) (leaf 4358441))) (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 742816011366238556284191539212) (.fork (leaf 742816011366238554634722770956) (leaf 742816011366238556284191588364))))) (.fork (.fork (.fork (leaf 742816011366184511439194325004) (leaf 742816011366238556284191588388)) (.fork (leaf 742816009595297080363077369868) (.fork (leaf 4227373) (leaf 4243757)))) (.fork (.fork (leaf 4292909) (leaf 4358445)) (.fork (leaf 25841409253391) (.fork (leaf 34637770743823) (leaf 747768376060085868192602570766))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (leaf 4210991))) (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 4309295) (.fork (leaf 4358447) (leaf 35737416622125))))) (.fork (.fork (.fork (leaf 35737416622121) (leaf 35737416605737)) (.fork (leaf 757673105447744465411428859922) (leaf 4210995))) (.fork (.fork (leaf 4243763) (leaf 4325683)) (.fork (leaf 4358451) (.fork (leaf 64325524299827) (leaf 29140480991253)))))) (.fork (.fork (.fork (.fork (leaf 64324987412517) (leaf 64324987412501)) (.fork (leaf 64324987297813) (leaf 762625470141591779518863147028))) (.fork (.fork (leaf 762625468075538427215415115796) (leaf 4358453)) (.fork (leaf 65425170161687) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886))))) (.fork (.fork (.fork (leaf 767577834835439091427274276902) (leaf 767577832769376733023948816406)) (.fork (leaf 4210999) (leaf 4260151))) (.fork (.fork (leaf 4276535) (leaf 4325687)) (.fork (leaf 4358455) (.fork (leaf 4374839) (leaf 35737953558581))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (leaf 35737953542185))) (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 33539064487963))))) (.fork (.fork (.fork (leaf 32439015923739) (leaf 67623924949019)) (.fork (leaf 67623924883483) (leaf 35738221977645))) (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 35738356244527) (leaf 69823350956091)))))) (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 69823350956087)) (.fork (leaf 69823350956079) (leaf 106107234672701))) (.fork (.fork (leaf 106107234672689) (leaf 106107234672673)) (.fork (leaf 106111529656383) (.fork (leaf 106107234656313) (leaf 106107234656305))))) (.fork (.fork (.fork (leaf 106107234656289) (leaf 106111529656381)) (.fork (leaf 106107234623537) (.fork (leaf 106107234623521) (leaf 106111529656377)))) (.fork (.fork (leaf 106107234557985) (leaf 106111529656369)) (.fork (leaf 106111529656353) (.fork (leaf 792320313167227029817276104736) (leaf 4260161)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4399639)) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 802244386511814693860875452420) (.fork (leaf 4227397) (leaf 4276549))))) (.fork (.fork (.fork (leaf 4391237) (leaf 47834058006599)) (.fork (leaf 43435608825863) (leaf 47834057990151))) (.fork (.fork (leaf 44535523123271) (leaf 57729259986953)) (.fork (leaf 110507965620295) (.fork (leaf 110505818120201) (leaf 110507965685833)))))) (.fork (.fork (.fork (.fork (leaf 110506355007497) (leaf 110507965751369)) (.fork (leaf 110506891878409) (leaf 812149115899509319876720754696))) (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115309177476872504115208) (.fork (leaf 66527500640329) (leaf 4276553))))) (.fork (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4309323)) (.fork (leaf 52232238784527) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438)) (.fork (leaf 827006209390692394298373619726) (.fork (leaf 4211023) (leaf 4260175))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309327) (leaf 836910939368709852820780105746)) (.fork (leaf 4243795) (leaf 846815668756404478836625424406))) (.fork (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 66528440164439) (leaf 4211031))))) (.fork (.fork (.fork (leaf 4260183) (leaf 4325719)) (.fork (leaf 4342103) (leaf 4391255))) (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426882073) (.fork (leaf 66526426767385) (leaf 67626206978075)))))) (.fork (.fork (.fork (.fork (leaf 52232909840411) (leaf 67626341195803)) (.fork (leaf 50033349713947) (leaf 67626072694811))) (.fork (.fork (leaf 67626072629275) (leaf 69825364451415)) (.fork (leaf 69825364451407) (.fork (leaf 69825364418639) (leaf 69825364418591))))) (.fork (.fork (.fork (leaf 866625127531766708720460546078) (leaf 4260191)) (.fork (leaf 4366867) (.fork (leaf 124802288148579) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4391267)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328477483107) (leaf 64328745918563)) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (.fork (leaf 57731273482311) (leaf 65428391780451)) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 66527500738633))))) (.fork (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66527500509225) (leaf 891386950115555052973120356392))) (.fork (.fork (leaf 4309353) (leaf 59930565173291)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))))) (.fork (.fork (.fork (.fork (leaf 58830516477995) (leaf 69826438324303)) (.fork (leaf 69826438324271) (leaf 61030076637231))) (.fork (.fork (leaf 69826438291535) (leaf 69826438291503)) (.fork (leaf 69826438094895) (.fork (leaf 4334095) (leaf 67627817787491))))) (.fork (.fork (.fork (leaf 64329148555315) (leaf 67627952005219)) (.fork (leaf 67627683438643) (leaf 63228563054643))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159669)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867061) (leaf 921101138131064978430174593076))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358517) (leaf 69827109511283)) (.fork (leaf 66528440377431) (leaf 66528440377399))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440148023) (.fork (leaf 69826975260727) (leaf 69826975162423))))) (.fork (.fork (.fork (leaf 69826975031351) (leaf 66528440393833)) (.fork (leaf 66528440393817) (leaf 70926621139049))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)))))) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227449)) (.fork (leaf 4260217) (leaf 4276601))) (.fork (.fork (leaf 4301323) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 69827377979507) (leaf 69827377979499))))) (.fork (.fork (.fork (leaf 69827377979483) (leaf 69827377979451)) (.fork (leaf 137997233135739) (.fork (leaf 137997098901619) (leaf 137997098901611)))) (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 137997233119347)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243630683) (leaf 69827243630651)) (.fork (leaf 137997233119339) (leaf 137997233119323))) (.fork (.fork (leaf 137997233119291) (leaf 940910596906454227163330347068)) (.fork (leaf 4268551) (.fork (leaf 4391293) (leaf 945862961526514563876414799934))))) (.fork (.fork (.fork (leaf 4211071) (leaf 4235779)) (.fork (leaf 4260223) (leaf 4292991))) (.fork (.fork (leaf 4325759) (leaf 4358527)) (.fork (leaf 70927023841345) (.fork (leaf 70927023808577) (leaf 70926889590849)))))) (.fork (.fork (.fork (.fork (leaf 74225961426947) (leaf 89619124215811)) (.fork (leaf 107211310260227) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4571523) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 78624276406403)) (.fork (leaf 83022322917507) (leaf 91818415939715))) (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))))) (.fork (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 110510650499207) (leaf 92919001325703))) (.fork (.fork (leaf 110511187370119) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701)))))) (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 980510172677204124230803816460)) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114912857825423) (leaf 131405532487823)) (.fork (leaf 4407695) (leaf 4456847))) (.fork (.fork (leaf 4489615) (leaf 4538767)) (.fork (leaf 79724190736521) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))))) (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 4424081) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 99516071190661)))))) (.fork (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 1000319631452557347465475424276) (leaf 119311307055253))) (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4571541) (.fork (leaf 118207768879239) (leaf 1005271996146404660473263865878))))) (.fork (.fork (.fork (leaf 1005262323854377006304043515926) (leaf 119311441272983)) (.fork (leaf 4407703) (leaf 4456855))) (.fork (.fork (leaf 4473239) (leaf 4522391)) (.fork (leaf 4538775) (.fork (leaf 1010224360840251973481186525208) (leaf 1010224360840251973481320742936))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240)) (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096))) (.fork (.fork (leaf 4473241) (leaf 87421711769627)) (.fork (leaf 102815008776219) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4571547) (leaf 86322065875085))) (.fork (.fork (leaf 121506572230805) (leaf 121506572230797)) (.fork (leaf 87421577519247) (.fork (leaf 122606218076311) (leaf 122606218076303)))))) (.fork (.fork (.fork (.fork (leaf 1025081454921766890906921844766) (leaf 106113677910161)) (.fork (leaf 123708011454623) (leaf 123708011454621))) (.fork (.fork (leaf 106113677861009) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 99517413531813) (.fork (leaf 99517145063557) (leaf 1039938548413040041170150916132)))) (.fork (.fork (leaf 4440485) (leaf 96218610196615)) (.fork (leaf 1044890913106887354177939357734) (.fork (leaf 1044890913106860332580175134758) (leaf 4407719)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4555175)) (.fork (leaf 128104447402121) (leaf 128104447402025))) (.fork (.fork (leaf 92919806631977) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277505555235159850156072) (leaf 1049828770395719859609753681960))))) (.fork (.fork (.fork (leaf 1049843277800734667185996464264) (leaf 4424105)) (.fork (leaf 4456873) (leaf 4473257))) (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (.fork (leaf 102816082665643) (leaf 95119232770189)))))) (.fork (.fork (.fork (.fork (leaf 130304812884139) (leaf 130303739076749)) (.fork (leaf 130303738880045) (leaf 1059748007188411278802929418284))) (.fork (.fork (leaf 4424109) (leaf 131403384938639)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))))) (.fork (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4456879) (.fork (leaf 4555183) (leaf 106114751783085)))) (.fork (.fork (leaf 106114751783081) (leaf 106114751783057)) (.fork (leaf 132504104607919) (.fork (leaf 106114751766697) (leaf 106114751766673))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132504104607917) (leaf 106114751733905)) (.fork (leaf 132504104607913) (leaf 132504104607889))) (.fork (.fork (leaf 102816619602099) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))))) (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 106115288703145) (leaf 106115288703129))) (.fork (.fork (leaf 136902151184565) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 106115557187765)))))) (.fork (.fork (.fork (.fork (leaf 106115557187757) (leaf 106115557138605)) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 1099366924185760434108920725564) (.fork (leaf 4555197) (leaf 106115691405487))))) (.fork (.fork (.fork (leaf 140200686117051) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 141300197744705)))) (.fork (.fork (leaf 106115557105729) (leaf 141300197728321)) (.fork (leaf 106115288670273) (.fork (leaf 106115288539201) (leaf 141300197695553))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106114751668289) (leaf 141300197630017)) (.fork (leaf 141300197498945) (leaf 1109271653573455062324326301856))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (leaf 117111478853765))) (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 119311307448517)) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4587973)))))) (.fork (.fork (.fork (.fork (leaf 118211393167559) (leaf 118210990497927)) (.fork (leaf 1124119076801887445271303995462) (leaf 119311441666247))) (.fork (.fork (leaf 4407751) (leaf 4473287)) (.fork (leaf 4506055) (.fork (leaf 4587975) (leaf 1129071441495734758279226654792))))) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 1129071441495734758279361364104) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4587977)) (.fork (leaf 122609439662223) (leaf 131405532684431))) (.fork (.fork (leaf 131406606491791) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 123710025113807) (leaf 132507191877839))))) (.fork (.fork (.fork (leaf 4456911) (leaf 123709085573321)) (.fork (leaf 132505178595529) (leaf 114912858284177))) (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 132506252353737) (leaf 123709085524113)))))) (.fork (.fork (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 133605092925651) (leaf 117112149942421))) (.fork (.fork (leaf 134705007206597) (leaf 121510330671253)) (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 123709890961621) (leaf 136905641107669))))) (.fork (.fork (.fork (leaf 4440533) (leaf 122609976631495)) (.fork (leaf 122609976631447) (.fork (leaf 135804653068487) (leaf 122609976533143)))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 1163737994057491022557568221270)) (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 123710025179351) (leaf 136905775325399)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407767) (leaf 123709622509781)) (.fork (leaf 119311441764553) (leaf 119311441764505))) (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 123709622493385))))) (.fork (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))))) (.fork (.fork (.fork (.fork (leaf 122610379350171) (leaf 123709890978005)) (.fork (leaf 139103322218715) (leaf 139103322218709))) (.fork (.fork (leaf 123709890928797) (leaf 139103322218653)) (.fork (leaf 1178595087880760525202285363292) (.fork (leaf 4489693) (leaf 123710025195735))))) (.fork (.fork (.fork (leaf 140202833862875) (leaf 123710025162959)) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (.fork (leaf 140202833862863) (leaf 123710025097375)) (.fork (leaf 140202833862815) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456927) (leaf 4489695)) (.fork (leaf 4522463) (leaf 123710025212121))) (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400))))) (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4456929) (leaf 4489697))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 127008962797667)))))) (.fork (.fork (.fork (.fork (leaf 127008828055651) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (leaf 4440547))) (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 128108474425541) (leaf 134706081079523))))) (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 125909316706469) (leaf 131407277777123)))) (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 136905372803303))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (.fork (leaf 136904835899593) (leaf 136905372803273)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))))) (.fork (.fork (.fork (leaf 131407546245347) (leaf 138004616012003)) (.fork (leaf 130307900334251) (leaf 138004750229731))) (.fork (.fork (leaf 139104396091627) (leaf 139104396091621)) (.fork (leaf 139104396091565) (.fork (leaf 139104127590573) (leaf 1218209169728260570747894071404)))))) (.fork (.fork (.fork (.fork (leaf 4440557) (leaf 4489709)) (.fork (leaf 4588013) (leaf 140203907735787))) (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058063) (.fork (leaf 140203907735759) (leaf 140203907735727))))) (.fork (.fork (.fork (leaf 132507191861423) (leaf 131407143362735)) (.fork (leaf 1223161534422098876556561989742) (leaf 4407791))) (.fork (.fork (leaf 132507192107241) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (leaf 4456945))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017))))) (.fork (.fork (.fork (leaf 135806129692899) (leaf 138005018599603)) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (.fork (leaf 139104664576181) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641074869)))))) (.fork (.fork (.fork (.fork (leaf 139104664461525) (leaf 139104664461493)) (.fork (leaf 140204444672243) (leaf 136905775538391))) (.fork (.fork (leaf 140204444672231) (leaf 136905775440087)) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))))) (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 140204713140467)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204713140443) (leaf 140204713140411)) (.fork (leaf 140204713140347) (leaf 139105067229307))) (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (.fork (leaf 140204578857179) (leaf 140204578857147))))) (.fork (.fork (.fork (leaf 140204578857083) (leaf 140204578791643)) (.fork (leaf 140204578791611) (leaf 140204578791547))) (.fork (.fork (leaf 140204578660475) (leaf 140204578398331)) (.fork (leaf 139105067180253) (.fork (leaf 139104664527069) (leaf 1257824460501553204927940493436)))))) (.fork (.fork (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 140204578824415) (leaf 140204310388959))) (.fork (.fork (leaf 4432411) (leaf 141304358969537)) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833)))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1253401) (leaf 1286173))) (.fork (.fork (leaf 1302559) (leaf 1318945)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1433647))))) (.fork (.fork (.fork (leaf 1466419) (leaf 1482805)) (.fork (leaf 1499191) (leaf 1548349))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595)))))) (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 1777753)) (.fork (leaf 1810525) (leaf 1826911))) (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1957999) (leaf 1990771))))) (.fork (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2089087)))) (.fork (.fork (leaf 110512260587561) (leaf 138000051691561)) (.fork (leaf 138002199175241) (.fork (leaf 9664815120) (leaf 10200743947)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 13690830859)) (.fork (leaf 13691347020) (leaf 13825064971))) (.fork (.fork (leaf 13825564750) (leaf 14362001419)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 17046683659))))) (.fork (.fork (.fork (leaf 83572547584016) (leaf 95667175669776)) (.fork (leaf 112159850332176) (leaf 138548129792016))) (.fork (.fork (leaf 10200743955) (leaf 13690830867)) (.fork (leaf 13691412556) (.fork (leaf 13825064979) (leaf 16107044883)))))) (.fork (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (leaf 95667712540696))) (.fork (.fork (leaf 98966247473176) (leaf 13087473688)) (.fork (leaf 112160387203096) (.fork (leaf 113259898847256) (leaf 116558433779736))))) (.fork (.fork (.fork (leaf 117657945423896) (leaf 131951596797976)) (.fork (leaf 138548666662936) (leaf 139648178307096))) (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11678277678) (.fork (leaf 12080930868) (leaf 13690830883))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691543628) (leaf 13825064995)) (.fork (leaf 13825761358) (leaf 14228414548))) (.fork (.fork (leaf 14362632278) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 16644333688) (leaf 16912769148))))) (.fork (.fork (.fork (leaf 17046986878) (leaf 112161460944936)) (.fork (leaf 116559507521576) (leaf 136350717116456))) (.fork (.fork (leaf 112161729380396) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 112161863598126) (leaf 113261375242286)))))) (.fork (.fork (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 131953073193006) (leaf 136351119769646))) (.fork (.fork (leaf 138550143057966) (leaf 13087703092)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 116560312827956))))) (.fork (.fork (.fork (leaf 117659824472116) (leaf 131953475846196)) (.fork (leaf 136351522422836) (.fork (leaf 138550545711156) (leaf 139650057355316)))) (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 13826023502) (leaf 14228676692)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362894422) (leaf 16107724912)) (.fork (leaf 16644595832) (leaf 16913031292))) (.fork (.fork (leaf 17046683715) (leaf 112163608428616)) (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 117661435084876))))) (.fork (.fork (.fork (leaf 131955086458956) (leaf 136353133035596)) (.fork (leaf 138552156323916) (leaf 139651667968076))) (.fork (.fork (leaf 116562057658446) (leaf 117661569302606)) (.fork (leaf 131955220676686) (.fork (leaf 138552290541646) (leaf 139651802185806)))))) (.fork (.fork (.fork (.fork (leaf 117661971955796) (leaf 131955623329876)) (.fork (leaf 136353669906516) (leaf 138552693194836))) (.fork (.fork (leaf 131955757547606) (leaf 138552827412566)) (.fork (leaf 139652339056726) (.fork (leaf 136355548954736) (leaf 138554572243056))))) (.fork (.fork (.fork (leaf 139654889193596) (leaf 2301963)) (.fork (leaf 2465803) (.fork (leaf 2482187) (leaf 2547723)))) (.fork (.fork (leaf 2744331) (leaf 2809867)) (.fork (leaf 3088395) (.fork (leaf 3137547) (leaf 3285131))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3481739) (leaf 3580043)) (.fork (leaf 3678347) (leaf 3743883))) (.fork (.fork (leaf 3793035) (leaf 3940363)) (.fork (leaf 3940491) (.fork (leaf 4071563) (leaf 4137099))))) (.fork (.fork (.fork (leaf 32280543248) (leaf 33891155984)) (.fork (leaf 2301971) (leaf 2465811))) (.fork (.fork (leaf 2482195) (leaf 2547731)) (.fork (leaf 2744339) (.fork (leaf 2809875) (leaf 3088403)))))) (.fork (.fork (.fork (.fork (leaf 3137555) (leaf 3285139)) (.fork (leaf 3481747) (leaf 3940371))) (.fork (.fork (leaf 19932577816) (leaf 20335231000)) (.fork (leaf 20872101912) (.fork (leaf 25301286936) (leaf 25703940120))))) (.fork (.fork (.fork (leaf 28522512408) (leaf 32280608792)) (.fork (leaf 33354350616) (.fork (leaf 2301987) (leaf 2433059)))) (.fork (.fork (leaf 2465827) (leaf 2482211)) (.fork (leaf 2482339) (.fork (leaf 2547747) (leaf 2629667))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2744355) (leaf 2809891)) (.fork (leaf 3088419) (leaf 3088547))) (.fork (.fork (leaf 3137571) (leaf 3285155)) (.fork (leaf 3350691) (.fork (leaf 3481763) (leaf 3530915))))) (.fork (.fork (.fork (leaf 3580067) (leaf 3678371)) (.fork (leaf 3743907) (leaf 3793059))) (.fork (.fork (leaf 3940387) (leaf 3940515)) (.fork (leaf 4071587) (.fork (leaf 4137123) (leaf 25301418024)))))) (.fork (.fork (.fork (.fork (leaf 26912030760) (leaf 32280739880)) (.fork (leaf 33354481704) (leaf 25301450796))) (.fork (.fork (leaf 18859016238) (leaf 20201193518)) (.fork (leaf 20872282158) (.fork (leaf 23019765806) (leaf 25301467182))))) (.fork (.fork (.fork (leaf 25569902638) (leaf 30670176302)) (.fork (leaf 32280789038) (leaf 33354530862))) (.fork (.fork (leaf 25301516340) (leaf 31475531828)) (.fork (leaf 32280838196) (.fork (leaf 2302019) (leaf 2302147))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2465859) (leaf 2482243)) (.fork (leaf 2547779) (leaf 2547907))) (.fork (.fork (leaf 2695235) (leaf 2744387)) (.fork (leaf 2809923) (.fork (leaf 3088451) (leaf 3088579))))) (.fork (.fork (.fork (leaf 3121347) (leaf 3137603)) (.fork (leaf 3285187) (leaf 3481795))) (.fork (.fork (leaf 3514563) (leaf 3530947)) (.fork (leaf 3580099) (.fork (leaf 3678403) (leaf 3743939)))))) (.fork (.fork (.fork (.fork (leaf 3793091) (leaf 3858627)) (.fork (leaf 3940419) (leaf 3940547))) (.fork (.fork (leaf 4071619) (leaf 4137155)) (.fork (leaf 28522905672) (.fork (leaf 32281002056) (leaf 33354743880))))) (.fork (.fork (.fork (leaf 18859262028) (leaf 19933003852)) (.fork (leaf 20201439308) (.fork (leaf 20335657036) (leaf 20872527948)))) (.fork (.fork (leaf 21543616588) (leaf 22080487500)) (.fork (leaf 22483140684) (.fork (leaf 23020011596) (leaf 25301712972)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25570148428) (leaf 25704366156)) (.fork (leaf 26912325708) (leaf 27449196620))) (.fork (.fork (leaf 28522938444) (leaf 28925591628)) (.fork (leaf 29328244812) (.fork (leaf 30670422092) (leaf 32281034828))))) (.fork (.fork (.fork (leaf 33354776652) (leaf 33891647564)) (.fork (leaf 34160083020) (leaf 18859278414))) (.fork (.fork (leaf 20335673422) (leaf 20872544334)) (.fork (leaf 23020027982) (.fork (leaf 25301729358) (leaf 25704382542)))))) (.fork (.fork (.fork (.fork (leaf 30670438478) (leaf 31475744846)) (.fork (leaf 32281051214) (leaf 33354793038))) (.fork (.fork (leaf 19933069396) (leaf 20201504852)) (.fork (leaf 20872593492) (.fork (leaf 23020077140) (leaf 25301778516))))) (.fork (.fork (.fork (leaf 25704431700) (leaf 28523003988)) (.fork (leaf 32281100372) (.fork (leaf 33354842196) (leaf 20201521238)))) (.fork (.fork (leaf 20335738966) (leaf 25301794902)) (.fork (leaf 25704448086) (.fork (leaf 26912407638) (leaf 28523020374))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30670504022) (leaf 32281116758)) (.fork (leaf 33354858582) (leaf 18859556976))) (.fork (.fork (leaf 20335951984) (leaf 20872822896)) (.fork (leaf 23020306544) (.fork (leaf 25302007920) (leaf 26912620656))))) (.fork (.fork (.fork (leaf 27852144752) (leaf 28523233392)) (.fork (leaf 29328539760) (leaf 30670717040))) (.fork (.fork (leaf 32281329776) (leaf 19933364344)) (.fork (leaf 20201799800) (.fork (leaf 20336017528) (leaf 28523298936)))))) (.fork (.fork (.fork (.fork (leaf 28925952120) (leaf 32281395320)) (.fork (leaf 33355137144) (leaf 18859655292))) (.fork (.fork (leaf 20336050300) (leaf 20872921212)) (.fork (leaf 25302106236) (.fork (leaf 25704759420) (leaf 28523331708))))) (.fork (.fork (.fork (leaf 30670815356) (leaf 31476121724)) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828)))) (.fork (.fork (leaf 18859671678) (leaf 20201848958)) (.fork (leaf 25302122622) (.fork (leaf 25570558078) (leaf 33355186302))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 31] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 31] [7, 19, 20, 21, 35, 36, 37, 55, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [281815159173344405303521547842500169729,2795589178279578608743152335584827031729545696354209435653,42512821916204311943080085215842311,147385978888,319035490701483669138864181300555681804,329669314647975301553575518833496035341,32453915510862602248068972507795470,43242988661935772078342186262138906,32886730854116157514563312765433374896712696565789,41657524977320113908159717963498964063937754140705,265862476172014914599720371986606067746,43162096766047774152942870219264038,329669314667782341296265542130132848679,138792112177,2482854357596726866464963353227261907308594,2482854357028740152465352216615341684690995,2482854356379633716879521322909747768463412,265863855316467392913848121517423464504,45110475893359959425771834543509575,140940972107,200063580217714666819527171200755896398,3347527697054273456135469600851,146314006618,43567507215594198805125342282715228,1633483645677465335101701452041166331973725,3030615042274273091762011050078,319035490681676628067450122950411292768,143087341665,3387150241382492752300443734114,143085310051,303082807254490927555939795688977862758,138791325799,2357312291659528112222404448375,147384406147,4318229862674610502618921439364,25150831705056463090072494893895814,36997412991305459100454209546621064,265862476172035466486209758873743003786,38944762012251705215302598703190173,42918232394773811676058716882440352,2911758289621937579575088451745,22717160450618391629140803428028581,319035490404374431752070216153469816999,265863855316467392913848121516618158248,265862475864986437616253342092771201194,329668097554835395487816211103621845166,138793685169,32940752796325297846883689118961850,6253339166755527228363011422649769097688904539356940079291,652582412246510041555844511447703263871784149504626876,6253333172773007740463954052591542253663437576717122015421,419654085438312279325742789417614656651353134108597189080806461630,319035490404372014638426850633068843200,40242836246227191659959081829175490,30506655569610208934367595385622728,147386044619,11182284813075556605964545660575170697285347266140484145363,1633483645677554510311172474085611565093082,281815159094116242641683191685897785568,34888270203713845317000629931151586,265862475865004573717246924568182395109,196739374185465904240951760203689398504,196739374185455023465907422772567740649,196739374185465904240987789000708428011,146311647471,148457951472,40242836246230734011422724123496692,303082807254493345407579024947864146165,281815159004980933183250920594776264950,359572725227535130704853184414478635256,33103031891075767715147469470044411,148459786492,367548093202244625942276026776160702718,146312696064,147387617537,149533528322,3070233959825051595825392324867,24502240267035117713557344344019205,148461097222,319035490681676628362688115515474317576,2989194518925966947684246950778023778193675,265862476112593792714022118791179669772,196739373710082420864938738382971080973,149534314766,196739374185455023761055319146969141519,265863855316467392914352535669999931664,2177945404152109054947954768107927327215889,38944762012252738341072510657761555,24016036887874255726649669692133652,2700651024622608480868969384942470551834902,150606221591,45516262685145530513867681840501017,2891948832027248034652402880794,33103031891077095664547994443878685,32453905637567794908869738300444958,265862475864986437616289366491743654176,147384471841,150605435172,2674006099871630507778622296357,265862476112593790500142602972738097446,329669314667782341296265610300122206503,4991675297234983329838289686824,30506011840787713978853240725082409,33103031891077095934748576775835947,42837340469862738669863241236418865,43486615319706200879726026239840566,364226159126784361067936842403805532475,366884615118354192813744456524366221629,45110574874154946254809482911420734,45434994447018386152554990564086080,138791063873,138791194946,138792374595,41944676733798531495709248820711748,41944914447302065171209562179834181,41945152189828673927506035142103366,139863691591,139864478024,139864740169,139864936778,139865985355,42269195287456958222492404841288012,42269433000960491897992718200410445,42269670743487100654289191162679630,145236660559,145238495568,145239282001,145237446994,145239019859,145236922708,145239806293,359573861141537155512773517692824326486,43893531317140859200334999466348887,146310336856,146311123289,146310599002,146312171867,146313482588,362231181219104962450660798535039324509,44218049870799285927118155486925150,140937826655,140938809696,140937695585,140939268450,140939399523,42593713841115384949275560861864292,42594189297145527381072347183255909,142012092774,142012289383,142013206888,142013337961,142014189930,43242750948432238402841872903016812,144159445357,144160035182,43567269502090665129625028923593071,147384996208,147385913713,364889637210674794196468412655600013682,44542568424457712653901311507501427,148459721076,148458738037,149531627894,149531693431,149531890040,370206549193814457688083640896721391993,150605566330,372865005185384289433891255017282081147,372866141099386314241811588295627772284,43243424431337890851080237217976701,42513475589652959781402306807206270,42188679704785031652210304428806527,42513198258443458378993460449382784,10385237520852339916978208663146881,135591640916524621905897586804971803010,159525372155780258743670604733745140099,44461577385755643651822424773628292,44786095939414070378605580794204549,20771099043283620086169228716380550,20771099043283620086169229522375047,20771118853951321331077884498940296,59180650076475635110281,2297891165050670612877856215434,2248321579669011972827378880907,2248360270018182584582919164300,4991675295168948019971099365773,32940653734522245101991312054686094,22718210241905592385379408646771087,22392612161006119100650665973748112,36672854840491327065958419338989969,30506655569610208934435771281084818,32778473712455160733469337767514515,3723877189607836879129082040724,3070244848864453459865458381205,14280401111625964032904256090018198,30506655569610208934367595385098647,34076795542902018729905407094002072,4258747085424375803567942341017,4654951975344502349295367426458,4991683760158820860556136419739,4991683760158820886948710453660,4991683760158820886948711502237,4654951976229964090230272889246,4991683760158784831759117455775,4991683760158820886944415486368,4991675297235325671585865273761,4040897443361007893925282976162,4040897439819106924385876054435,4040897443361007893925283369380,4734189810298395324043813130661,4654922961124831598195174478246,3763492480381300689683561189799,4318229862674610502622679536040,4318229862674610502622680060329,4318229862084260642467617575338,4040897443360881786538109964715,4040897443361007893924746105260,4040858754192879256252285456813,3466384448821147227396076671406,3783299521305050712456902414767,4575714142308998702819847901616,4258801487528998338447463879089,280485769175771770241790212776003834290,280485769175771769356346497237945356723,2990996125904086208418188562868,4892646137688395506226247963061,3070233959825051595828613550518,3387146613719590219267166638519,3387146614605051960198850875832,3387146614605051960202072101305,2773092081736095763897082188218,2773092081736095763897082581435,264533085590115235525574396691014422972,2773092081736095763896545317309,3050424501049698372590720651710,3050356800613450093205633241535,2891948832027175977058364953024,2614616409171798506208734876097,3070233959825051595828614074818,3387146614605051960202073674179,263203695315244031959065851200922849732,3684254645279851767947855532485,3565402728330794740662689599942,3307908780684086572791647113671,3307908778618033211142551572936,3307908780684068547398021353929,3307889435804919377075756274122,3307908780684086572792720855499,4258801487528998338447463092684,4258801485462944976797293810125,4258743457023603474596907913678,3208861486807248399025861431759,4714380351523042100809141457360,2654235326722504952678078091729,4872836678913042282991576289746,219339008541363719832000028015075627475,3723878398533908730527935631828,3723878398533908756916214698453,3723878398533908756920509665750,22717160450618391629160596516934103,301753417108369114557421737496029630936,3723878398533872701730916667865,5031297842006212819711761977818,4258801487528998338446389350875,2990938095398691344568707125724,2990996125904086208419262304733,40891873363221060489675871935042014,32453915531416555043027916178330079,25151445760794124894372229282468320,319035409274727554664651217958094246369,34725991123470780792301148217676258,40242687682544654353612947718672867,319035409274728764623614601508596748772,24016036887874255870778056203440613,33103031893494947303777252793356774,200729086443508504259230918422594785767,30506001937267399695828636403503592,33103031856013376667035917302731241,24016036887874255690620872673104362,169495393658293794857383326989485019627,186104251986515618374639465939916263916,265862394982975929846273871698412966381,1633483645677465335101701434026762185347566,18956896697781943777542482729209373357733319151,281815159173344405303521543441232433648,32129357338286624995003155664179697,268521986819198963469550526128688861682,32291636424574613711617968346075635,2199726134496857268584501880913789425422836,281815159173344405303521543444454740470,2308629782568754278570187909947237839671799,1221353543926292782081726249414979082965652575416226297,199398154735203475227950520507151290874,199398154735203475227950520508493468155,2177945402285968901788788544664274152722940,30506011840787713996916018015605245,271180036964470045170167254869570851326,206039913258080851337229192398461047295]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 21211282551901368378757345825805820781575022710083467894232735305138348527713988475796985353176336076371755420333435639782996412377777098013622071684624421515698774947687647343179448032932100807552361195623507418062921428649220985114730831890575842869743165849347685833184353093887033609167754775040288649140592196575409273840640046597749536778828436189654344413198629535251843001431472476013722607633102894059553812032006823255158144435333025642359506706986230625107548794791051487072329376651197917248065200681068280740972227697641182092980779768798505733476989494449306315498594569186518278027528869404198754153909474032725393601118329721104616987026505211332406244789338701604805181023028025525716238557888073068285213999525882042255742629425792319326867816132813576739722461668547704500056769325757718014033749621513499724054148557101793403129004328683400367642433401117768696016864932771465360428192440070636175960831165118454308960253060036230071978843146713970307755311857713523796085138692269285533522149999054712642226115716844141109430468747263301081721106639939210585045337810439921179214759358153071856546275422622037654550885328814696328898387855215393636017936240037633941265047230823136425360711711079485738833453424376466755370412861967943717290548656020443149210926495575734568469830445327749311950235413825715604138459045027542801450902957925322033756411901928056814999543970617078743377538023282181350705677991842990454616217619573936391227918307758887536744531984552111179914217371140522985622297362553057669463664159932699229189538709940264231569331339955017925360008588748266295364936591261659879922920595745881191252476548628399598518739842781464193681337633182046006326937921311440909514644890738022160314824414238280922783922556927164687690424773072533698337118271038058319199514210940577374702111544975955924966947183337613567040428974132477642296063009665149645160437945725015161533205803021961516788746790138671121446546420284054903691418011251438614638206010373568256691765491873668882331283774829188881546518214524035119510323523740917499466165377347973892414373002866153009977397508632933612927257559218814176950287821292764814324052564269428249888293871250350273168724352088561435987622864599747970868996834587102051057981334320324433053808374262197844666623247597347224475471365882603226664273024618085619769276617680964263155510181075413012520274264883353232676897393285834232855201487052618957586049512692079678669119197505962675856290195702631008891618432881302567980686437020935567854143304683556455435331485057187981083490893579846799160819561336238255742152356842367565509987945112011952457777405500872906758698520072711671651952601860234517850737853084947688626954518743966789093884220176942304007879132579600944022754741791859171908882162277399923200873575838796760119620185486220662459547809438666634243771398094867353089895067375465503957662455227097445396731169694928992398442852556566594000772215677462007133475662573190965680864006668000081334597417767910262163433413812357399422701563726195538823991796786842984111970839081475120289315405044792901583011225589424341683715043792008070636336686930782863164279499803275977230370284492676239542430157431205814367376404697767424179161909002529146664871385049610545488480473414706849279192637721521443919975570196813323331152034292091876681492275779917231118448414183718345967219176200226309454047121431566550343110197914932250350409292625171470292702400554346313325485367402861248542669583045448798464411295498544501236675838316526034421842567297193063448637050447504900813333740886573927525212874065696292471460352849985337001068060834660268523275247007566807051766980149816064074701209047720564604722733077798910792864866680899241714902569265568300724140602169750734079596455957675389928435263825374117861885075223962792552496750732971205792085728685906697407842354516668378139262107241144873812329404644220644674573672716363490299671219965320655348532626771243488228755892047055210279466199010888758566126939400567856204544801173729932173591399606411939696152827069865795320418022385916214250203804889584399589184257702814537532701149379874093622567306006629529323197242710561314957915005383675292563499381140258143671497559170267905552454217192867486818323008991363300769953884247709448675848350939970837645331029757395333117861330691187941018)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [25151356598886822672937838188794368,25151356629110853625134667516383746,33103031856014409810811432210633219,102823137798,350240833855658953094910741431879299845851526065132039,724429103592760930811696495538710682568077868924277260,329669233399483758415451884722773824017,30506011845625926320801134388351509,55639722121949175288345,41472622673340239647259,1619386938898942838578780633379662794171012615104041503,25151356602513600131865297724052003,199398154735197429860928588432487322149,40891873363221060489675871934517798,2795589178279533827553755881728940350952673999460558279209,33103031866895037335248278162510382,15659525655501925509137795014300217,35569628373830396744252,3451282952043067304059568562065002666404997352601125336818370084213313,3114387163260866635003179209519665529958732354067818975811,359590979495213620351065158932565987909,24016036887874255870778056202523206,308311653630198815061905991,3138748439698822351143627207897035612669799578315847209550,20121873742474390753107191638790736,22717170371062339221214503979192914,281148273476225094203528567857938305619,102822023766,667548920209655620978980172276298277568496991574823519,32291804823107943934244923040174688,7224068506856297057,34238985495089327314007140776120930,30694478365452695750578505420792423932226797933161,44136732031640519461830117791208042,36835133924361464179372770690437739,11182446442734372146473777401552246012957926108352424972908,175755920610967310222256269048404811150533945987697,33103358710874244301639474783457906,40891873363220617767842298336121460,24016036887874255834744861137048184,42919242638477612669863699335615097,1611718202510116595827754823650566471946874,34238985495089327422093531833012867,40891873363220765539929082092589701,30506011848043778176238359223702151,264537061606031335744268153004509729418,304680595463693408355881613,30587577290922746492262432213406362,346269247864191388985578384743951602332,24502240267034084713908012895900319,40242836246230734011422724123431584,23772113184956777227649297989833381,42593892126243182842902128254620326,5345955121123722617870209873124931323830286384676016100008,4460508412449091100293974130459481088507089578,19311102275136391848334428920025771,37484250253795317373500202836071084,2945653662325387642392008808775321917985457,581523426735184633529766588,39025376614408082485717330154623677,4318229863412426204780931191489,40891873363220765053507331081671364,77468686538934965745797228211519696234614448591557,6106201629689971032643061297192766459433238862681638048455,263868309531021187855779076074293826248,4040908327973623587412740674254,3005543359471568461047227035353593365795537,265862476033328148629048984453708780244,2945653665165390465651328046436760768877270,78199437357601746432914665002230946865159430607578,2983740695566686850408094564701134404326111,4040896234435188279295571399394,41216391921712681521544140972004069,5934523216631897545209417691522471569640767526808588784361,3763633925145079588652616389354,4318229862674610502618918261483,30992789678530975436446945351537388,348278099692785807195385091746758464238,380176407275923842260080016913644009504578146004177650,30992789678531418158289324976575221,25151356629110853625134667515794166,3211666669366701461346791100682493295813825272,233348806513666673932243706,319035490404374432932769940856003105532,30830530399283615249887734573732605,30830530399284353119650682955797246,4179574539400897930092743856896,281815159173344405303521543444453659393,115656466918002160514734288106978284290,30992789678529794556580458625995531,353595011656118440685056017081438376717,32453915510862602247805088911627023,329669314529118549048597859022709199632,329669314529129430118718006656287380242,319035409274728763590578918982352376596,3763633938869511260075741549334,319035490404374433523083748017005662999,25151356598886822673028008880935704,38944752108731390824156412240728857,40891804034951787901631410703733531,30830530399284353119650681613619997,6154882267792998118155890910144099388672193548376363832096,329668097535028354859142040314178966306,21824526406976074435153575544984355,40891873363221060489678076327498533,30992789678530975436446945351799592,281815159004974887520666802760361186091,184166245466987527707668448957139101836551691113260,319035490404374433523065733618496181037,6154876281482291610777537947851024582776945037676667802415,40891804032532165086690102686552880,981873346420790777589646252755808890103416147543200563,24502240267035117713557343269491510,32453905607342287965035601620112185,5934523216631897545209418259677528479744615452311449637692,24907452666731128339593557740458813,265865153628345960063431576791345009473,32453915510862602247805089448629062,265863855375867962913309200399693517639,610537646405935733722714956,372869223916712185822030097051166970702,2314074303928459933772449005826705411281743,40242836246230733434821234062299984,2983765287988628399385571060477960200262482,5422347146567455571,50825423756639865341094786897528080383617032819811070985507668,4516266421989107334582192280407,319035490404372015081022607610384225113,3410846323654057747390462996128354905523140403417829926261051965707098,40891873363221060687834260908544859,20771544752475598581814812256703325,25151356598886822673008211764941671,28396621437383982880448229996860265,2896559281827520084878133753036496224457578,40891804028904944906032446466429805,2943948836627406061170542579514286872836805487,30506001937267399695828636403012468,22717170371062339221214503979586421,83315719020554985076369868652564372709303847883639,319035490681676628067324004564632343416,688508681012107690581152170054530393192905584014660474,40891804032532165248863689605124987,30506011840789484866284316842038144,30506011848043778176200975827374978,137394981068106678619490004677610706138087346606980,329669233399488597660523219790216041349,4199315081582879372452476130184,1687884955885731050479803688379008391418763,319035490701483668991254199913860305804,4040937340422406845862823629710,159317506259678829891143126767422125453718011450255,40891843652658051479105632250631058,319035490642062547843209503895595258771,38944762012252443229196128323900308,319035490681676628067450105356346200981,667551843212930288101728562795298608306681577958937502,319035490404374432932787937660447495071,3023781979426753887303492626358528839287417172658589575970894471664954281596162979,4991683760158784831758849020839,5031294213900534324130001359787,33103002156336307969303137751405484,354245183993966258135752028319805182893,16771848274915366012720954539729816705060508592,30992789678531418158304713575732145,30506011840789780320482652052034483,34401264537855543892709526683784116,4040893819092900780786527540149,40891873363220765341737707232859063,40242826342710419710403518674768824,33103031866892675971851859368383418,3070244843846939071816460440508,2177945402286038239729172541724987471958973,5458375943586419646,6791441433288086463,513823580836765399746220992,1743213026321420719620910224324,4159765080920656583240406111173,2060145019929749903983484867526,2297891170954439494140212548551,1663917155695621200561049801672,2357312286936585098231711634377,269849835393202605098054004270403294154,23853123972656866553195402505589707,21905457970150020451226353882207180,23690844888787910067430565584409549,21743495796512383939867094728938448,219339008541363719832000028019639030737,4258822046794509613990517609426,18824324433768419273541642602255315,4991680133381109779898933351380,3050424501787514074752730403797,3070244848864453459868679607254,38944732301690909958125396318753752,32454242386275208689749951162651609,38944613459448024149449728915936218,319035247015448307599648597125761078235,22717170344465823363538493326463964,5278660957928441062175480714205,5506661971942742462745298211806,5189555874714732338171133432799,2052697564505547653836002778307406487196640,9189017832389480430236138319470428491570615265,9545829755566619437608026665286368587707454437,30506011840789780032221489575269350,271180037251703569454864601560876422119,40242806535669791162333526314456040,40242806535669791144319127804974057,19473312030734894866170728116917226,281815159173355286816489695824438399979,281815159173355286373893949836869506028,93545204544137028224929600528166740591274952627182,539063102945125399739713841270654805054447,936568737681099577862738404155463601230832,149091008780065037605456717042326952270141921432561,1592405056183803951818944812885491337569732450139050994,112692047957266513633027763320181787738772088451085611439756275,101249260109736450451357585315287813979383682529965960781108212,3379645445208622541319677710403041800231713985940878486280731569394970943367156725,600866239849018700325065718,559762761982121308385055735,552509207064433533336818680,24826798475877689233681513030194169,27422946905149825990960751887619066,2654235326575021078678824129531,38944692687610538143571344817656828,1121706276745075549353499596241443775452157,3723874771756449886634237400062,10571789265257168571770549331311640063634707455]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 16154252069338337814107817221173803365472909834891710769948877686488608509525473761579874681446666504818161067160617255664085100695717059363873540262767800839474861967120285568523346339430806172152821539051050710785941758427813886129519282376413048557926099122512028742330358091305409934518853956821528846660521063297237625965026916772040679845404888764243817588744315645364004927042505196413731020295902577617954756733878140534562856949590633309412576851710762213410610890189273253727316965768976312296788725615063473862086679375981336827903518654124294745732982490480016566945031507479296878639386896978353970311378743708938377701168885288905363309364791428515205454519328633681659541306087884448316282845162429459035147702811188541984965311221633799793335160107856244664865540768343142460730851542753528147635728961472272529506885135951599542621324493733368935397437656720289510426453983027770022848326636175880716640813246374791442166527446046663126870707729256295151318728588662272088635711523115230880722505224057125426117611588144092918430002944494736340739077558640002367653345496657254384695540277882220553104974415205788881264637861733747689376134726426424436442838232001032951248886904583312404830269505113774505833000820150912922532852118872724869907131036061604956723470802094758583278214166063034367231902833784848569087447689539237368619590539369292126692221610612008145807694553601129015495387935725412397132018772189630093725307582960116519497027864205354435777551492244428089849172474310964882136684513548837430663741681474596698358834640210747916412352563803030852647016776987250478843123852542689309967873652456897709723172479694783283830444006850214758859445675250094056221816453221801828922782826421926210443111298897116357318152173978766556774246885474426921190149505775821994256343435927214538032504744416346381687047665394186887333745914916907359986173393605015092437089970662621784519647474598836397990863369749986342680828858177353421476521309444687117222898351789365608454894045989797522526028975574744374407654509375532684079449910980612011139895381367908584055331106556401263773368853129228304910301638078784779946610934478114615261276569194177427441612913496353477504830848480288500960533012319550337048591500619294514162944868947446429626186723174900331379994712665635914085781010511066324942582415335954090014034104040161326278039612019437278254049301530093961069251181111615191226033538744427220886315352349310527653424504756240194892695774398523974671579393613690265139593494617594935174412763707686430902389385330690170088364250461092938078015242909849441605198414051108820298839707468125296993511457823441973907372477483741784787654927891444395640490459411475590832112950943217225317591992220512218446918498047590541961728530250940023193828431822149769268774451915699128004491538938785466649626596224472033460829075033696536102937146630637081404754522209787279116774637640249989953816381970473039361778174141072905553535559664130355275867116191948082218968332710595651515624853938787068673429286938078842570333866276883499407083030600355214063482811274255975126237534197029721268346111495787138223531061699777238314242634719856862635905945481885329858091754523465569360219944735146927595394912755487790716384294013812204556130784564826354124974578913301140877510998280951162303783050471133239024182070983946773925299406338173807638884175161690663585832759046588746339561556576370634424657707036400678872576432836108088278138197871595211413119547740060285393506385046042884066122507051938715884662609545534399003647596811036007735449811966855085632573831623751890678197268355580934801289317369514269013853822245189507642114727131211769009989213734183569693204702326206522133552630712274633667050589726882177326834297345574725071347539054624641731520853882409446949458316564960856047396879666744768361032624830477945550508055443860258858383243115556549314534157801129427264141937584386873211362834088958326519571373272466829453060660338706607707769503294498432390685882687006757414530449104298554350928458510414455767424)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [65803601433731127897626039295072637952,13756353510408509964969209146172753866031431495312917140482,12359528821989312799237985920685984221209316862271096361987,24016007217213620471101816301687813,2613538737392645261733671389052576612750342,319035490404370806155329021205692814343,4734152332860045432391905285129,24826798475878131955539282059432970,35374939041075628631368500943393803,281815159173355286816489700222483829772,319032975355870601331167012330057798676,2613518133952993073985524102247722199847957,11240893310916656051051421973447144351342859287,38944732301690467110166834501915673,25151445760794124876340239392347166,265865153390682024259572017104729674784,40891873363220765503867293818197025,3070233960267755421604531344418,33103031891075767715147469470503971,334985658654306910241633030043521291303,319034922496905530538442114549614122025,281816538377208335130078524237524767787,319034922496905529357724393042636444717,36835223056044292726752563427382318,33103121008252814376552237084906543,303081509101033622452874475175386780721,2945619765632192201302304208273492752602163,24016680692862766306410236666450997,38944762012252443247208327810126903,37484250253796350391174927640728632,4040937340422406845863360500793,32453905637570303936297335312094266,353584951580955029456525739244800513084,30992779772591628634309001083589693,14026033775762673969369580742389133235788091291207734689436196641924289600,40891873363220617461566731174319172,3114405128404368110328124311275138914223735757562986992710,329669314667782341887047811617607128135,319034273459790960130052846059988718664,348265037206904216298512341443081999434,319035409274728763442752692241749251147,25151356629111296328960446655403084,25151386339672239178087044234384461,3723877189607836876930057802830,2548196547413521760945906534529633717195855,181245383063859464142528046711726023663068332430418,3114405128404368115794575498863585692045426717101557879892,30506011845625926320801136804271189,142241513373874291186351078287916176471,142237781400592817451453629440527668312,220753740257758357225245843344705404844103937418381027116052750808823120663657,304679414872072690944316523,168832402253072904805204450328117482606,24307807068381469058846105047862208944503783713333265234498672,168828507178714165331621670819485946994,136927035735450210606335968001480758390,21454493039755100130200386345722516644255110268,3030625928657181679599436797053,38133366595320494925206556000752767,329669314667782341296265579513528194176,32129525736819955217630110358279297,140912772552032865212682853712222491778,329669314529122173022133580511510533251,6204275357994770615173125101727930636709212803936614225028,329669314529127012709926773347981988998,3990348574405391206678052089638221838754018057144171699816081957950604,13437687229743485444007286856968512748183647722318112101517,246643300622115935575381134,16226908237829729717828490520269982,30992789678531418158304714381038751,154207811313836541116068635011416790176,1633490956431442165436743716830364886471845,2967267591337741304600777894913235848331333398338193167527,9456626760144984625595025211040264206002787499,41468604950067456087212,4922296238466564743541885768879,4763839913438036068354797868213,2700641054682156392084973366170418409772218,816218675129198481184769226952754218774644818650030269820006569159,55781335518675546322570481790832105262975696912298882554233512283151495116781804642433324070448764126,11717663025620073232092504571754815812866417212071006568453094938171386951728793490672,2786595441529701806182591654997828965258719907455290391334218463867706213346153752,343621988109384668554817142498200229197,484800654356859102218687848,309095714152520371322263837389132092086286933339090186995936437183606913941741791874904640148929041374271844592489858,60267337089545602217233129960381483690054023911092753977677251,249905005630645305594903428385948308958,6155112741486886113075970789435009239387274908466633872864,184593096968442134477940079319242903574037731127144301469914983806294722836478487467869908109469272477301503119866975373978143141513182418431]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 7377670407555886574842546082038945952815024095119355270770806667706718638228773851952783289101097448394753130018773378270610311230761785335841528312367922407428693779008438924837385681556775206717504771582704633294741426548512919252759491035221191922590642747222603662101337600638592307630991170143267116768355345489034423389214192271417450506545686295519750759439018979986404024459359803897279030110662392733025166859139658190163433441699290577386019179510839651465067406822653347881467968421806471933646631784707970838281364041339790818702456257983408940458031059191254213724923413341404462413982401324924918289496496172905803406125412666692306070926505859491733556669139756888162141733534071745481225257273566579363378136727007599373543365505409247788138108245277645540967400776614179658798650961589157690097570320874965499401485530883905642159535171648322468174027328002344375063522269376454600615713262808586545405390133062316478234449828532250286154459909500250123691147300863108958035754535411354249704485731860057971389454193548538759774459763694037450788847728483870690702518122153907612082571012238325628357238944400731383563437669587076698649028467133781943757119326460267570409454072203388590216804848183474284880434902626785571893563714724218497692048505645475449472931187442128056606885487522742859736730024974517085233159213266306193250037036779842776858465001022111771560694476924966148540916710204273320863363335465467746083515526276145780457229224531853657996615455803356269537594694984880277730542459365999303217053660808575983091367879639046910994348337527484860900683265397687344958271556373421442959054154912346188808647280584956213775862358699954965135326455354449606208889264446805776197764510089999679316360239899916654447403930226737646468411297648786133461449514536830540867564809700919869751363583242594612893537551467724654402234951364987334971928518782703195259797090989029551148349495081106667957947173682218434275808902176035950103046616684351209921741535042798261091329398475932183516133544598301434443902015608632103661970264603436871049159560089137538354546199949089154441516423593108568642625398923650162349614204773909711614286871712174258063871608010604673404846554151986160017592880029820730400296042449222113802787626835510742913742552165305251127694427752343137041638792263744312711930676705148221255114347783841785024584310762482989408814297539460977006511718820158899245797816233563944647956890223384527625834832840439790391305830068322247309877302300195404891015434718292896447432749097989969775559175526043500311269327662922335924092942923257538903067474456759870351058839323552464971611122345848823028424042609643256773443120544122486267841504943778147918251553994470097190164308117619277916382013871310845120601264228523204064942255988361306242975178941637622722015265345414271357470921608636079118583144692794099842595970416261773448476663548213075523395733648507510472572358331130468370441892965663835760673476797641896046986677741089187530022670215834720697390909361892802216079402955919746085552921901968276592155614879024859760682078787467649220696803967399418302492205634186091439496821124540659583894056243283123321620768564664598703178084775777150312665022)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [12776008300748285719172212175508065496342262917172655363594,199398154735197429860928601628237469277,22123733203013410323652672107092287070949283715,2532112090638445649195415855123212764029109689920740133234159106955892493643287682996566805531065306944839494035130390492,1633490958135798436131585864389392719026148,12750704536864190436305028998475340384730627497930654589466816405493582251379049989790577065039847,1633490956431442165436743716876544374839274,175391615686404775042788537245604577907584650319857,8544930106934347740576952734387077915811166727179819736168230925122866319810339322538155369928699,49306110867707235727246442109036690569706645353964490474281364510219118099422343877954563851161886444880534804479]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 460154199534191029914255889432853100971928146407802701118335021083663837185024479454808102811831485279246307318465887961602029821406232112729706462872715682249043186780671334051676122256424961232404622607589383618392290527939251744619831567908583495019644150683848171010288663593430894588236894924931990323682425069573627396708479894050134504179534894832991518496817153382906627270869533994451218588524920960360877321742370178488023051490922525700974803654626134240128502280678710912143436324313999359565287933694268785735198507457439249049165718819368649400478750072438690708810218198373160414531201257620687105676693962040959464070100703345367964308445873724634307569212719186086209877638922157581152283796330395996313558134257368777491603030197286080436269664482064962878401183473948216348566974107550948028658043615512040623583912896623178652610706061178821267393964997819309768370305387092499621403900828119001619884609655268977565303599243499411049858778050991874373311834720237686938536684254915902280291289885355374724048840356679866771355101557221246825024937867137357286372325742204513643305759986182212256164662138769947669095284801512300918303196879331367708901317838065144760250238485023821361412308016227971403497854318574093555590012806239943719440278397578173254919349618500149883376892579261859896081045472334033140867652014404431282580173618425241301891357679307770572381369551347471957404475122974394820294085785050395503342455418307851372064468882332778706008277922733122460145678535323607769665379292661356906678591601311364888660853946506298088706304054089430360828316306516691331427514937226547898595254153897997135873754625059911359806001199225755236322718740054299397956277441802841813546916801115665529192215981565313666132028656275972508699592558726004035055335572994003288737339536949241016886448538727767042062344832701920882897590486332770312531079050948420575462265642868089597593195240531648705402523386771146183854992081809776942189890668770004385238084734546366390961271820090450448559895734423998163424563518665055272242843762004068881254613037263223705842275620321060825655019254425716990749124943850911333718963521427371480114861647590397888393645100952261335719820554283362574843560404175344125490526355558178201553461180516475734334700561773287569557481384120274752361286782946402969642756635805441198893820743697676127766971284483044130276217597989190755283897482538695446529650629046971331003661867298471760080969460856568367011757586730197424867179189197772724512450860364677623618269297283166610493507761749694710475194258547554426658604279184386669319465159195116455666743056664112978895290871539527838030641450365287831565924275532094713773166821115063912479555874375202635315435314350022129251657823763946656123577813150693767605723485916747087740276777285664201928748103500998217304076)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [30992779767755925229732102632577126,319035490404372014933574755810274187482,149555026402185488368925382456721807579,30506011843208074879754457489086685,2700641054682196021889349703053698919766285,135595210937540812545601171073221630232,26612502229795121375705987180402982,42919242638477612525739710871673164,1393946129934675051210714789601515558803816,2931641506007522030163795941737,3723877189608053087095567915375,202922694987925399229962826088291908855166833121659661517357637953597358213335514071046513,766340950262079231487502350312881400547585578041219442,1168690358751347282832233961886,21409940550683814015500961071993285420085025209,375980947594694902639860163,1022704966155479647800223282337692553983239350083013900316496418333218901496977999455693412805,38944732301690467236267626215774662,37731410423494065540960667358684833746203838603639333171790683039377380109830486586322406313510912662961152694755,19392231949819658418051854184323562,393316570852793883419671847210203547099664906485098952079784155638,1125539691689748458884706715735645171548789262101256702,2613538737392635344913401337986495377971711]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 718226449944145915192016924072656014622665197115179507877342731708435142782185387737382970877260180886656761105926867606523072752793754980759231143301015500652491962771850090663793691389556913004996988533381243035334375531307661359705451158391753487718239070287492715504319954172267478518647648738140731046832215814810633905266588956811112576302851719422909111608188701320313032904129753975962274990749197126359013302825970626401545367608764341156493033341634090533522365732303630922301468855425514567437623071474994036600816143215647297170319893182400699074781764465163351726233853992282452132276537420543955118612019438385373765733675938673597207652714556795086087274869921218017973211411957418540442032857681113031827243763446652118233809202089234133402121941306559863183976094127015225592488374176574812707572629396478468574676292601819806401629476959057734747313742346367982583533632063709984332269120774593263350970214912884299114989575761879029438180736289256688904530812226527027505899192632792651730169087610151200074546854661198682221735466048566709851867085616222970724638792416903836494772701997201902526084918595653513116503839438697594310467249960519938907664597663723365547983417357450837802253861670452279285003064891228177491996632394047069440091011738272132811562815746134901068858079166982852538746642580258250991713209266438562611869111488229262164973059619212325227597503291815276161028742006200560202310427769361577566747196911684637972395155484177624917920287715682907141289929394322190247723191123270777275628318650286663394490154930561782580562832696507322855608160804170723712568558825217989376937647432622871291344763305856957557948214522118851315462982335925852909790951614431604537372452590302305752891456061707366955466801660141769386809711812492592091926054712473850008640762808378253481257642962014392408957232205027135463139973109330067870046815997821839177308920224220048704332620888031904906473392734022848962088759877015823493294767585661985114839124959846398972654024380478126361516643943531077303875942877905154440507529756004243952381146305358596295959209017108842456309301548763883479387358991128536052061878715073427023885640329458078224905143513940368526410517506315849663667144473421625929956697126463227610073509914011646464619441140316675059656848051048659040423909988525357152133581977231580334287994474959119232921142863488416565196654489289496805444869347683646855337003800857046552350318171168436017987403386430731396071412454548153593707813009087283098886022371430263915269700262855095596693148739498509159562147659434458506441528872691102518969845261674618175047176679931857310028936949093128125240504826810391117919697923180563490117601127387162871511723875803473517746668583664804954506440517971009743627087344049197149839324383674377750532360541453475162696739522273287943796275005678195481571401413148915634757878092988881953604797921816416688918604009260871656643651076490996)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [24621411200791088832907351224762786477389519391,30506011840787713996916020431526432,200722352237824198404741655111963613764,50825570852265084049555364189952630091380471904312773371632199,346274197604137992155554800413258619467,30506011840787713978870835596466765,3723874771756197649870732565070,3127732325039527745604680447705646202159055258584277560282988812704360,8378056120748948019319050608252304745127657105067025566849328089961799732298526974516007220124265,55636695267561569360491,24501764877506079422625064637536877,39025376638585418070212016077150839,1990840929911387899438638439034,2945653665003042101881496248761470667528828,303082807363433277790512233510804232830,84777220679666618501482018417386090762214306093695,40242826342710419728417925237316224,33208048899189639879299,33103121026386701940972257842305668,319034922496897067024669129619146807945,160190797628375844008818475186393651850,1154373383806760818554080225957067528477324,1568460177171815787977549467101376294105667460831451789,40891873363220617479585527731231381,487103097461595606283941905473415670572349140380135404555961735830,766336201720004092378735696252804650225911020802546334,37635699905995768011423,21454493039755100130200386345722536435464411810,115804679451697776324903233719241789124983886864297069650448425080933629368996,70986097948855078525606,40891873363220027454017541120989863,904042538405054520206735004136839652642361824641325740,304684876171174607630834350,329668097554835395487708124712564955831,696982703006201149141095281523255478524607,149556242702973644214725093186376506065,23192292244223195757911975666590705919085583832481577071384278470257446186645639502547,41216362200273177273388949485034199,581523426735182419740236504,249910522426246831590897836137736346329,5062059176377817818,6899527824344980187,5602491131662277340,528330690672140949842696925,1257893369531417499053366287070,1663917155695621229155599882977,552514816676287322310941411,284475319283485937386025818922207812324,13381557929048460877951862392864289683249961701,38944692687610242995666165464832742,40891804034949573950036008528550631,4040908326202736129948345113320,38944752108731538506195392974035689,30587537599458577859914863338429162,2990996126346934166977589484267,2618956005115722827073431146116895033662188,199400751517471341972912908955254397677,34401432907374064076706435740998382,17201266180668074366782574914968303,22168203991082365338950489356980014886549723888,9099640609738175341337735748691994143155821297,10170375857001340951666617063927894624812014323,1225160094415799626671530250858374343826165,9858040188345236865205379178384832275390274294,3746884566095299774240540212354951202333629175,380176407275923841592788612216203480451954149431548665,1619386938898942838578780633379662794170942243138018042,12359480894965852105428767893878324622444580557197921884923,829430722539901510895041333311429446092980827607409831383094205180,32454083908189515948727101232257791,2945653662893483291477673104445602160581377,311059149052260074369877943639727545095,35374939065254882893413037703469832,1633490956431442165437481676724689107819288,6794696479046873177252178602487230022393698938550680371170499952057113,319034273459789750909085326251461188378,30992789678530975310346159543753499,111692738399683100404630209922823803274955539188003401443941151,1611688949432945665660492614297829444262690,154206621398882254031371741836637405796026535746339,1619481206735886925697465799583976506983322694540401444,5120266296382025137159217650469,5517645512284330903669730790481197573953383455060086102828,329668746621658108987289276138883914543,272040927112167865797188401,330331413260606753860249995571616226101,348268120747190697303721903636255611702,24502408681282565147809609071139639,3783298311493643231909436431160,209004190202985290212489565707303977474180671610194429844553571129,1484744640039488741471854957520386981009779830059408189,12163028135049210092110840634411582883666155725260825795390,319035490404372013900430986895120407360,40891843652658051479079243971468098,2387020432536191848845735893827,35568799742263810333509,319035409433195970132219861733473262411,303082807254490927555939815480187165516,265862476172014914599720371987679812429,304682514447501226649590607,3723877189608053018925846993744,1257893374549112092664405269331,32454242386275208690027061110643542,4922296246730850216960745413471,246646251290467012370209633,4922330094145600742679947516772,2706079589647795672156068588916929617730406,43242790587904332164017820275022697,269850646907496839518949343299446905706,1197372493953162497846776390133162770485986347610282860,481294886743071531530262490328596309737561817087993366139835911384658069560184,319035247173919140771246488768767597436,4040908327973623587412741135231,3793307012929331458127099534211,40242806535670676606049064372935556,2931723717389609693915447040901,329669314529122172874451541530777230214,196739374185475576975818381134271781769,1365044001117487929582151065568485915669247294114634636,83493362579,42919242638477612705896894401092500,38944752108732128802005751679687576,196739374185465904093413836410226580379,4258764010828590284943047990175,319035247015450725303713873794434079648,3971558296559678165838218009512,334985658654325046490326663698078276521,2613518133953022785756425806671475197909930,329668746621658106478532082114384894892,38944613459447729001544549563112365,3763488853013401885057635490734,38944613459448024095406533387492271,1484770216318142044903510951230084994109347639131118513,2613538739826831527035297970810331717442483,41945191780934879439988770720226228,3763604910482614922182108289973,44175221098570815194371663376369194703139023567184795984636513747338795960,84046469850110802072894513320179534366070098238393,40891873363221060489695663143820218,265862475864992484459050771678291827643,3379645445208622552838611346162548842885383754365417311810513179578475685016247229,25151356602513600131871896405056446,33103121026386701670756280736947135,265862475865004575045682733644121643968,121614539713,688508680566027437772067647218855165152768149472811971,44174156035872258157305605120974153777110331341020938656411693126970252229,60520982777154146545429430468418849346481828433016120159288580300928850888,34239015205650270163133738355104713,1633523528116561655348899809785601260395467,281815159094112616011798300387513211852,303082807343626236128838351819945286606,364892720602487060701889076130604981200,7347243713018242054952814382815207109281564835225693845520810108263379,2983745349406244160167200772485892754774996,21409940550683814154179264562179618291006708693,310729504638895551163014102,42594228861654922140162273453513687,301058984228279786949450712,40891863459698680153276421693512666,2613518133547226022741543096328691120479195,310727143455654116340407260,38944692687608324534282503429561311,1655305898862643779016312449829838001588293648456883171,36835223056044292600528628558699492,291386396377116722596289509,6178951883965701094,6034836695889845223,1198445654524530915345621425128,137591650000816304290885302208671783913,3723877189607530601369071557610,3070244843846939071817265159147,38944692687610538269672136531516396,319032975336057514745211180689144191981,4040937342193294276938134887406,3070169885723486248368960379887,16815872675664958238704902582917512275242884080,4991675296940123655035088051185,4258801487971918354600901942258,18824136277759237722678058017364979,40242687687380357523985071749995508,22717170371063667386787811067304949,10660992246051291232709833960288233147169381366,2613538738690739283408006592042623638182903,30506001937269170583242117917481976,32454083900935960995010528359750649,36997412991305459100355252694817786,265862476112614344452955567487149677563,1221286314494141865281691146182204295640849046282181628,74539973609174110999244498037861259996090169662461,25111374164238172245371089979251752240819511995244608151985150,45057957038783595772042733325399715621046467983808039257962271919890111487]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 220513514268264806011925683216087575194872337764531689484417147757086726354905233224019211492365805279242492504673539509970787486330250789865243822134841740231126557775863846065663529270276758625757632594281193138424594154738969135424106381572040371261655873739115427543024146201914157541147224782374031913082891447804824334939423264592674898273204228177067962768633111666535903547003476002380611595744384913951643109394076599640774688586125397911462617340079751930640978965240409322333825564527031415270904737579976169261802396858111147374829603268262217318235376103080272406208255881730570386559727693618853384361480678928240880642206205754236198735160974998644219932282406634404558948099574315282496176709128523086442731848129604591528132631723797158613759939924160408331233725289185704012581533025615518237820664628933241687295350014541438051145632069468176990254849640743074228393230639850640981790963112400146700456122402252390586472609564339528319935258535303792272550837747698782475598475649113267829511873087028110778518099004468686300972905693960420180993336346388516345474938170207070117184596568718126654322189641398689271722263320955277308429053504206143962112348214555931821545799975876176313881310804226197588354335579354398447961607263613192586714910212571504310923420082717845032799131425808264811698293358560583954060153690883561161651701092837560206164280876743563020819314827374931835369973035461041765043788782649044309767138953360167583245513324793930334203630556426271720494730120646375560806069254406756332056410648878020758788807298186501143865810489455851162522980447485134021961836622190065466700989292213778006952009492536332636453133129878964057259024154189603264877957775846690157202476834725578077445217794984451984349715583122325139147910112653057780811747422186044478722348641474039069804688197928129060184523304576626580459407364944385913599814593520192477355114375462952843537232627398800209527477461235976496567055665675340622412714907201656391983597055807801795366701995475483766120393580790195896851624755457405814802195831493264502095355754761737274826591910383581554707105910359790291531467864868210912503375201851786237643008494426845603490524939258975446454832275168409665019491482785703262222828468367552397232726765686409926678165961137044933221408627818627456267637673655580313213178680857780601999236400461361946991536988012628400851844697146093991247610579711089738751482685769853318984568683435618189216906793035498173599393987747536181533037996953397448538263060319700241009074890817568118650792445325537206051915764173048519823527824098084246559794961062914450666494003193506601836717857633102192361326077063201318338893372896064783986171853435302811147835755774578328088530794474670741261324497484742342333869959621095292823759399123508448585819301589402184798841678387155774566697975845575027654325814120844395247013356046897582257840757259011091640370619599222908093839902278703892796743053157234930002887629754413010182574948356268013261329950355151402703116973316117720533817938032201310029527859035222322029500429991763162757278264123094195183727634983713841861028718272993125937226220593230511418733729584259288462103599584939720399250161777257401240267588634128374751851561089428013588124007411404713378394492159867724884906882638409470876575219448842521089833551950724995570001751335333317912570546901781649181168665863350881785112385193740406354776797718802219661544607716828477495116445006176518365787506489137981978909584419872133356898935823175527031283283160254637672676534950046484979512828790435070159364601153368162604607364652601940106645070753617633795654477109247818146908954397322664329339315191174144328620536455751168775634834877453943655560405344602639928174896403446549812208112764326014175420482270510474661035249647912352725758774516)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [896880336061797125848732224464746961582222269924903367147205958657,1682343278554973810899153884948971041852191296661536440767828999276282008463055875,10660992246051291232709835731265736215833746436,319034273459794587054833357395172793349,3723877189608053049712171588614,111692738399683100404630211916747015727262487051245867122924551,7171852689130904356884039805209204887546410222123194572988128459889672,2700641054682186115951184123086608510884873,319035490404372015081148708402098084874,2945652335774669882840587608024853892176907,7493741920902604821494337157426235093335251982,4991675297235109483404413672463,36672854840492655231531730990111761,268521986819198963469532511729910946838,285803573357166325509965840817676753944,305895277099815595864890393,2700641054682196019471498946560762988338203,265862394982955378107340423003516705821,1633490956431442165437481676722488742386719,434246950807196783576354652983953739838534801580006079084205212747901264337954,17526022438165122384938038802652195,143573175902571902482464604693735709732,143573175813457146091221425414497246247,17282633543477911718144584830032936,143573175902591246771408067452274613289,78930366636681277383358921801664944666308292123690,18256278339762797904717730736905259,218945261953392403207065811670189422831333069383167772578038050326640438156334,18256189204453191682321272120155184,3356886934795367668647056455293467445628613479755825861313786928307250,20203389661713357760995915603516468,18256278339762797904717734495001653,3100767439649410560557521256924081293597016963630586514011089302592574,5392367845080279598006532418532445147215258852728299426456544569990209,40242836246227191659959081292307523,94418791852240889849776438524344251364979434571123215900384329,3356883642982538753927989059739582901076285267521336242366757770501194,12359187517876831662860384649688542002627778006794498939981,265862476112593792418874213611289975886,2053578965613285729128390574782758178093656584034235524968368246653929501912586684116708039763,20203300526403751754772220039896151,6155190601164376980669905455356186615660201646751578725464,17526022438165122384775280746339418,455959624281880594207457401659419693522835327983093745427024989096516606368862,413067848947618416440507314096356399148960743705181609269616057439,310730685230516268574317664,22481764696864365978713250381948857272519138405,11476691578006406639354169981451836382467424556456184388718,3723874771756197647671709310064,246649352415369137393900657,21410027668951921011793511981593940522873265266,246649352415395525672967283,82218566898380667092127034143288419116917218352245,24487530512332052309066155752955808954492984438,272041222134148188181240951,272041222350320970295024760,272041222080006036606295161,272041222278263376257096826,298639951637141840999095419,303475654915600357697920124,4892628003063159413461057772669,303476244868965620104174718,301058984012107004835667071,246649352415333953021811840,291386396863569254026714241,21409940550684382071551687123234531013235711106,17752705465696520666855187356835610141976304771,2945629070471541742497392685517787386748036,303470489178569848062876806,305895277802548662353927303,829433938818943040241684831136034725463326674095988172782049827976,6204293305964021849747880972350492872285559585544893504649,2945652335774669882840587608024853892177034,167500090479324277924234959525869493387,135591641421668238086934572148893392012,2613518133628385375343870085994965228723341,24621247863924197214586535063643237004173778064,2945633724311099052259302816453534715092114,2613518133952903929002296812778121249299603,175391615838862575078426341022737398252152260271252,2744202514560287074307487035907721170132117,22123733201684182357578317176731392629576965270,3675922120612558503191724158053081503705739191607037601171348099437354761497091256,5001524409245114554554289364154,186770164217079033570787635986199321788,281816538406928568807560027383077805245,22123733193708083948709896741889625447117364416,319032975286530240881651204341461195972,1365044001340517159638940237045504754370606542339972295,329668097554840232224130352129383636171,22123651519956468661881778827332888980441406669,11240838857760146470540994792313558736434633936,27747554613460819483820634772544722,16021760673546077207248864348673745052884951937547103699109217257310705168140809580254766250892508,40080408604720179752289622802013408,281815159203054966246316565255330995426,170160737763506024155083658787740327139,12359187517876697847498826792533610787322396242126925929700,43242790587904332218061015803469029,2700651025433954389870162534790335255026918,90988513391783359466809758316412630699326692662504,348268120747190697303703873840288144617,55771502881178427024302173961019924718989359157922206217790627256769551609,85177525011676075432213097588370979497542100747097872339049725,1430874418966315922334559121982141036974400165837806846,4763839921702321541773657513215,816261460075327195177587784684942204063995907581281390810355866883,11794780173476202146501375993091945110928130699299444497668,22168253010354260074910582461324775384540257544,1439853885115203738766735539733194210149611605997395211,2177945404152109065830500916058021631106316,16552110119879189913861961631931666,55662369265544404525635253017062915793493189991975206514170742078303640861,2228525416273337059143915674910,2307766878742468438976168992036,149554945381506351909769644736504143143,1511634441906483037417120808073454267625195312184302891,135594886102061205287595577845611765038,2482854357028740152473764021991543396212015,1655299687480701461550813624761061571206204144747027763,412553494449969594825588140942959544810270103099207137313941285738668101836091,32454242386275208690022663064132924,135594886379373072271446439554760056128,1110793309219824218929202309082360475524418,16552080483069806115394792084249926,2750191027716461776123369841655673297775888291958512879503225559031111,1110793309219824228601937139674494038875464,5392483026582716063783377170459519215010022446392522754733348930198857,135594886102050323774357156702569209163,16552110153732064648387934969634124,199400751517510029960630087488926784845,166986910721631725499954257769785119682230566002002,11794780176764893062708754341275770534218167381278669151577,16552110153732064486260550897245530,6204293315465299296996486947722732359787637924807246749019,1393956766030310873430566640343185587838302,389015665854497165559485925957627940632223956922032268458814791123310534335840,35374790529375720544320199003348322,24502240263406274219328813442112867,265863855375888514799546379110627941733,206045998535596562614660627683150175591,265862475864986438501787129623377091945,319034922496894649172777626213091908972,99637515488993774511882497780891338393183357659882884637793645,2700641054601066381056892156778582926302578,46824669312056568403605637610715307467072968916361826759885423137411833211,210889337318391387863234640395941156545235439649976864891175557344679573829184936527535486,101248867497546571154179850257742852268790650889956985707371904,2964481049333252500500364138537515371264071863707792566942660882419756262238985603,319035247253166647574364186325870976389,3557545518960942226200570623814320179046821605683298030781017309219681616024313223,15543018739312972270616820155809084596860315140796930711754448088775542522371323075976,231608254516123823039010641919918852390551901284221276473863463125874240789897,434270693030329064918181577411539631463201058524789189776135889834239601155467,16552110153732064648401134477909388,16552110153732064648383536923057549,5392359616352289458784637100205836757168820245400703525139887526780304,30114510195243139147803673548497984118746114561882316785427847472762382935011196411284,2613518133871863435571655308329280086252954,34968894670705943948740704743071132,329668097495405807579353554372299038109,1225153447951302115789199343938454469352863,16551714038312839271428872621399461,101248867099450697477177535888531462433346981426368389920464294,16551684322915012263957477455469991,135591641401858779311545324515786137000,250681026075840542333389544647627027934524451362853487294416632710849638858194754167938473,14117814964212909890704627625729453,1655298956819151119749124970793101090406752535816969649,3410846323453313082520795672384351699200456145790676551162834593390010,3557364590397986580874958751366026155612674419194151590143769004299077921731026364,135594886379373073599756154440619597247,19472896004295760472518568494276033,48414526213845300745960197132476855237168940838675650114756036,329669314529129430118718044039682727366,10750260561054345096115864146117693146976165322,341255885380458688772686970759646556324929128007572939,1511933508225450146124908545092009096921972281512047776062621541183251877546008014,159317506259678829891143146111564467730395163205071,25151386339672239304205425986215377,10691616849073520618759418477837690191982738108078270160339,155294897748235665600715561178638111400505945365974,33208048899180513074648,22717497187234038727180384435707354,3733773452382399229272198520283,1955674406267098468827823931714668297087651860607831173222342565974673112319659640362317422059,142239728521821914217734150374436904429,2314069649764344432093666645027575531183600,2706079589079798984517560458050987320679921,1125539691689748458886004789940607029177147085636279800,9955758586038777800079275015757660716176718192136756633081,16552110153732064648405533062209018,16552110153732064648405533061291515,135594886379373073599738126837232016892,17282633533802962881955643863211517,18256189204453191898494049670536702,18256189204453191682321271583284735]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 52311572021560703129209970305834531450863561124111193504217946531282014678638453704456972606554835030118707150447299841087065396817864843321889140743420799186025400492530155531750517825738681437010877987958362383726988296610500790461972145920856192370108884957238807207857780059778584179307302266774886517789910791515077323063573196693124664795514837365327979610117392216855507404596164540412125792483066217452330343393638126218521301041451578471757112112672216882779756047409532977890240985395659462814449568468562827203050996835245026338208022408970260454058416728877158108067479293896599994221822551061310316295012015093574104494243255450731251921829695621404493612238416468617859301267795479313523935860785191224158566747743095102749873203129554011250908135291637745596974672967926444636004923821118735031942668918461191703368483542537497851465276424694882965549288727315217764057283427085172617850944110248648925097491294456608476475267936471176842504092088327206537672483703479321329251384054780190225590401013808261090561683699230358004474494171099339381164962345120915922861359196189365485657477904487871405318081680514911772048102235122093696123527119312250453882843730985642446722451138129668629546428100431118601545418879026894848195091284733545693564355257369264733787187199164107671601088446504678110799430385450851368423716963899731068330843677962845546849750633794174098176080650718111017100721357259960493796232439702214631876951491920066469900896839898388744469835032866552176689144641155212527105202781905533589326312099912929069269558443958261787379975074525924298537708363233733562811932780528601903771788540501142336387631703169520000240137052210409264542976563228134244516441489118292038670500355303278474733853505315448501269156089644718237181810546757875137733452898709289217455795777253874425243864447713801274320914063792144400918936989915318398858504274657514151364618550759360812938458381051243584121116269861502846513528310139878537867117733650861197459081483937116452705277587028190367688487558513339518699532749495699225113413872716001660631458023148449805565307457687502467701901195545718452756042737722895331500869041040139420726834774832839278790430387330806098097213576570863396455621558607981640145684199943070500172500773706311963378716995221737832067793338878402266725555736741577504871756442597021348274320920526807087904830948093487985826433875615563278836151628418260027343443634700142705217975107209472030418603124577968945875822977977053890232558274207792301904743249692384579359365005295575293460692171698061745593848460666997268360078781522948781580500578795454948666198660390504731097009353313589759460253567469590565989751397226551478486650032376735610835709064940061251105243626835634690537993075887323182697098660406686791959666647564196966140242740174641319703232640690643735645430992879768197966917730544142628339473068213054648826995874221518617419331089010071528543070535943140872089612574398961812607918257253527161919334264587703860583285564080245001297904388661563762347267676828825559851513462330201969420819068911930752873101175770871133248265651987139950831478957562431011188726345783131170366465615368358560654951202735908195630453499447435554518606454485092224499427841121075583330342527045349348665570036623404946200349843233650134170528529158690352893059687108286516593388917793580403199317793029166696893960761592312981781653656055569461099140697138770899914453463584686467065284632413273044875854098516633389221363522672986833604876883470737336706871957303319520270794059090471771611212356741867165704994679916158019459146354041739446470219031164707444560992319563240880829543269211448882941304379826158403732268691603876457590360131292872476653933123176139922194606915839438720193557790582402174)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [4496487189458531811587967262208,16552110153732064486260550360374785,135594886379373073599756141236546936322,135594886379373074780509904745420463619,1530045116562918704804931792947703772716548,2618956669891979996362351722724697548660229,1393956763758641370435054260725323399568902,38944692687609210104098830517542407,319032975326153995316497954817576050184,281815159203045293363984093528150253065,1110795972868429607096891570885245406551562,2308629784191426283486431083768666331029003,2308629784191594663889563919468065434377740,21410093003166613151569098569582359395034340877,1225154777179297909166077461707998999485967,74544077245796951433209424433646090863729721843216,265862394982975929846273871699486711313,265862476112614344157807662307259981330,22123716860154715132592202245003142427639684627,175763413710352018892423771940087183825352669011476,2177945404152277425675843727775407912001045,265862476033364420388494451030402539030,18956896697782674023524839184292133304971566617,11525731427275499249240287905803741621701572990028358917660,181245383063859464142528046712168997722416494419486,335716678188044650405684795123983556857408237731160988139623915039,22525108485020444354670054635901894350579703334,1664286461628648242467886543180065812881931001758850599,24665980024079140708085064659445589224140054056,106866382523552348052270656142297110596224673970117648985759275,26616167261050737963459201374085388772359083853959100240828263161282436652,22529564920447023900224395037251377230388304000131564747189371134250425901,92085353374296319182248916018556430086236807765551,19878781884483704356580555111669296,20447135137543138392264401372192308,10928601193751382138478831485197938916015349318,34234252704541965284840356221662586393528105018234697907198736732442959433,162846981197690506089107907476075486795,329669314529122171988863605234615164492,2706079589079798995397892834582649893035616,34238985495087261260583918221631073,32940752796321755945883348353392226,24421279056166142626007520176184931,269849835125803929687234926823872372324,4179574539400627661335319780965,78199437357588453828368921826249213884457471942246,9545829755564996775510255447602917581751295591,218945261953392403207065811670189422831319776940930833502624303353864346377832,19392231949817444592563835421564521,381803262333926726758383811045628766512312709257775072646261907050,269850646907464197931379796361904627307,5392367845080279598006532150879945956699946152014613439718149543435885,3100767439649410560557521256847857378387060853824602396255907370212974,16021760673546077207248864348673745052884951937547102807041296360545674224578784476249101518478959,34239015205648204109710515800612464,3557545518960942226200570623814320179046750822298112563039333575857620681106366065,53011559207803840932383238368473398559065868752956358953041536775772184178,46824669312056568403605637610715302019231460145753845463337380061551795827,210889337318391387863234640395941156545235439382357030149266304846130755183745412763229812,30114510195243139147803673548497984118746114556434474140862112353935468162398020705909,76304398427740979699321,22799151749705249625317774891720315,34806635393876730585349126732783229,334985658515641909215359181392602340993,137394981895721247422608006584546630386157712350851,448722287447681984396653435101329577693196688677977734321758128841974889193092,7601824478795902627213982217170425831083532952834128780934,249910522426244411968064900240135396999,249911171522778895336062573719203389064,13437687229743485444007286856968494613706039640736659807881,3070196483567347374698796457610,209004190202991276521947024443583815735476298502491496488538054284,383170293290776873897545078451226198637217432358461082,10750222454752815416339398364817625209005088412,1367956773166933881716780915955209795055396854747635361,766335835363242156956460672416501487271633223732141731,167499279697923187757306212251348999845,19472896004295760580622556300615335,1897334821879644692105415532779380692007914622499342556102785285109287063512293032,250680053029394819384420007724801293215935452681173520565928161720263874570372233077661364,335717482981166873182750520588047421515098471495193351609269722805,30600711190898503702806340899368533681586752270090944922485506156343389893956573535937,5885393554066143165320172592973641255688850755575443660483,5885393554066143165320172592973648510424666308842564394693,84415795508103301034608657880075509447,140908553345369851336995864646817455816,10397706961086877358226416943936101276415707977469247364809,1287211000938248194192015269913801671556442159471894223,396613204716541692353102342407587460654962950169943814494378303185,16815872675664958714079925692000700931390938834,610666544128035858666073198653287049505301031706271443,92085353412414586441376878132002128659173420080855,78199794223950160370394478400014237047993388474075,2047324826974994350136111331544929277320925,327010533979379768693039598735644270303,19554609996348828022038472472076005,122688085734,3675935692758930265552288918200469263087586774487190273870027899272854250746027808,246687868396579062969799342556582423642235259813470229229476178318061504225264468092133201,35040001483219216420885240578062853821124548508555081577195547772334241942630236297752494795562848424125610524908830134312820,166630098950928988329686214746659561242931917004725,238730393072003543075642398584552215094708061159447449071497804723406469529657349893103565,11794780173476202146501375993091940275815148051141451325392,239228019909724146511349783073679374319971009721255645370863307708995724955442266821992426,210889337318391387863234640395941156545235439382357030149266304846130755183784999208361963,1238728958560221285585113999419777006746197110775282069327808847191754292609100870948316034810383282839551]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 53459558784095506491201285673844709754232873268132201737699087841209811690612981904570394723026956086238474823777766446608443366972210611704533817160328446206479206552905222747941003573196880804544592434217944891326290465566844238147887126032860973478179384130782309906741209282687402759644437725047206768034225231852125376859705779532793836153202807957883065867634469996469730946274336043903125943473989032938978230133237122339136165596360145442197944336095616434929997833163035538902836059558141616203761851195453114846689824141040706702054937686980096474229462556332178609705922377613695219939113872992222044399374238509001249721866316119163670574950271923288069512498962240367054103666394825306258448903653796980181533133119205514182508726671203029061211876737689010099674285258519082276132568781709551253489992977193746236742213972243306164699723146723059687338566051059677357262904451445896085035364588155798599736191009551097425711432021595581557235305076780621129951142627219846373347018617431631500665475762390650647922923386037820141915479896663038907408998507077765981232739108177866635618011829739279852309663822456977947099394532323988681111798117481891971338659202799157406873644870629978406113081245653733790438562959502869055357276489940524490746732816237711543903376269546916106611457138746984055349444149421570094258534119614844797313208068480576862337879586207888330219431456691438284678063062374171960271722264488829279326194252432196285008491320669241393858138632162163425798536520169137327001614291727117366486454034769659684343373796964049544041956532512176411876220222683351070361365909153919069821954899111109421847397958658562161236484793417299372041476061138465989633217564380092783248860412324958470095493923468816004692905317712040822982471555286840108649772585975631230450261880984579792799064612693390885821451081940446370307259196681017483547661502451499663933655774628305772297851594833427534486389529895625852850329230449668501682793526615926719102453055363167000037488227998829076054247522985198607956654878669717933734317557890569543004353849095851223076353933574647061411412885475988418729708962377960927948886988242209041757452379056007278720926648986352235649772702446861138806821943858819889939314694469120150950634647369101475392766816501975277177551902330731792536058910358006129098338042137395951676838447508613286807313830493732076322489141733991394052207023818292466040341238652037444400248069029911549165769801917735482308065563670625676784689150003488690275674606043394496847426901990891679455931701017591565298989961904406940261970657421258647244994125009946260667485127165463696424315572542392184523840512550899220340757720220589135188541822134650715506898400901850736369059825763962273801702523060490499946633481891762477710271266953222339867196055168279698801834271476383153133623603064810756478584482407394099669520702272994841176883044594009427589237811750481923075288500324146227786664088751704144878812397235514127109667624847972439030587050179723867782479361138248735696344897097220303821286296741115483357925937439232712814212808821855408116781131222454726680418054803890060283651559956951320523243963815181775019674969915230276367705721609103150401693698650332977302263760135487907818745655186)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [115392773307304847625647816731886294434243541962160076698231655203183822981279008340320277,6106180666640031551436195826185646284480469107519362736168,11182356710187817178815831793618833104697081083741862371375,1860289496390541260015831995275625393424169519666715237896353875198218654252638256,1472789556467699679737117295941459285877931250044575793,9808875470464307182360792188139246187601370136103797399602,30992789678528761538894738705064029,449643145917441625300875498195732704326148734263700606054710613708222886944895,11794780176764937642419085428382809929964543181268269408460,1110793309219824208048722376612506736238798,117578077345806411454810878486853002058140096870962887965624536940743439266027989564315428955770855646,10928601199732908119510952913265070687276900575,21454672715490974443876345324155436172042576108,1860289496390568224900620687710522692651406932847105469665791021818214337677992316,218039863139298810821784469862280418972967506194151942473497066080219792023937,1629741686860426646930181180241101727163200833765016776301934934097556154681271512250962157961,181601927160290922138707557569537931938065868530152,16822853587256666376259733112313231458192579410416565142483600792338461822330813174171971300205055]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 691471158693506853166275816969808829816125048922531917929046131506689681791948241882552475936036655663580479866945003471867560960286134882923758142920466508405823614011326802059824830093542661954339849588697611168412323049071229253302193659956507205892269485174137918367347192381154253210095243909306648845582357700094400794932917371877516175896692100954643050246438343805855029776774220400888986077429277345270727193265802309065856147039349836007917847223150306602142044444744866401042055524966202454715590540145357147561020466432344743154131472063284856192321092490293729254376717164668081624901752662156576339351400033869774519377482076338472772197737661397138650932085140437400010612648400015353757541109979427655669559111472999051385422362004325094583841445422599475297167826679911990518794667173485294064429278236745653146114909258100968737907534826890809871850829235759993354942147920962460983671659912159752502651847719440895628608207306820969311402284990424479835683571414873745862392105191793975854406209231599221562466796759633594182438224583102556511211581321382159673551689323878701630569862124464739975577404581598512657820019047358737582694991719621735182896423335756640344171505287791838430060998047155498664763044975232952685301027229464197298925880917479063490950003418916510408122530348199861812937346986823503564215038649222563045008606054233842846372571777241310224182848608763416654729696786629930222436558300332576658883873688260438483246438070878103317558798806463324401310411312757140811644285599139320660844317000873221833085120221939827069212679252416655066775238503758325709370220998113727792035639208472449938532353766914804287593905922608852598830007945592335492524748015219986881506616726912697684830411867085695157691796192990929404949432867427750664529127239347306789736369855409089327207881504005470040206220052095326016545419015081269865877516800056363279626835420422637386684060119652633721766176865327598607298696346871407511827518279111174626511831989588247943040348466202327450534836750726951344328256658290503111290714871228290046313388784931780472324186748338143812587355685503956614913260774641992409168102003440440429565175477898783477993499156726281021535315252700919920649000783217065948813278660874120503129398326301829657975776899468494979893085487048775224909770188963529679567475796219485118013543370240283815292517088393094540831190564418995172574442773816762063017987100846322003876855659933652840739264393725574111743844626206291890498719964747076586886188653940820594718974286476040614550469257779005528910751091959012000943567996933929134389683802478630870216301114830198413687393768790121160427029060686507353873332182404899341784825765445292809573182036007724194500974085274222550599157053968233522619553519210445859623789448399142009405618551539286917841438791190896520856247495951205)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [227086120164860993654276366610794115391888270215296523168295815870566312813114,82219146734094696815883159527205742446690210390593,4268663896690812249285673230914,5709649626613681289626789465787332008085660236,696978714186240391800145342597554038940237,140908553345369851484623902216149508686,75532267775728545130506660050316179610545361544128805023556176,1649824509719089043944039834956049789592145,115392773322132566544373071778737261608861758708132382470869576764846225844870889209340523,140910500526036998345082586677416534636,78199437248702083610650336254552289804313048654449,17363357078312674246103364211024510,3733810924949907868757052727938,142244109759989255511391707133850133123,13350888719520519788886494703976803125390400088513633029960239280036610284983011691644426398474889,29141819575896318530505956778897564930204682724805044732451760182137545148428353675914,1165211240132801402200662282172380287378146,16554922240316159057234980127534265980592019097918333774684577762859148158191420452617161468388080,254556735133948095196039042850416075506,40990312092612540387980157657337747827646586879145954530573890156663491816924925536060461746467206621253394201448377391096588,175391392760631855992157609661174602783945940149046,8807596923402910758685527708752924528131793252885038823394151618321843958523917838320682550803997632827073336,2532112091390016018701827028551148337027749759290783876249612514406764831554601463427334096133083217366453275499253834561,3383869919932440594995563600912717736980072892412906780274305700209497,1786187082186450615712077729872226867542717732542176042151384922554766892269839289,82949853005719585707737715835538937075070500840380,610666544127905186248112317543410729163736821077746623,8807596923402910758685527708752924528131793252885038676259613918430245110240197499203986185283765153961190377,181601525757770372337516460725442443569594850878445,780526833976138594648831551508772508965207723451004539093502559710626142786331801594991146399133293394220349887679554493058680151127622538503167]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 25075588481257005067898526371868947850519333220928693949989681516837638635339946264653917801442858364943438748950899587048812610768916115364928799835674548180691191026608520734002895553202352476798335951951851442794874720548591155364026242023383180376403122750288466946477799059048011303290196219726894438373603704001987791419980628490188104099873409965378180884979640195413280818448945068544126451775251223949849812386920151750756748256149951041214417080951831329738456378438536394494736284031404113211161491121137538602702773030226869537173629387176606976046731963763417450641990068731918773869987118389199778205535220668238214210493960228992839263921786296887053721415320104505602234434986682952152619928401753066667394877832550393268216247361970650200691984728389732566914513298293813723207373141395038730718948159637043390201405794358705976157874700626520443008893295474139087076905786710347842116743254346176656337348224432108922335402199489577971874328644593598892296370141554184156208637446792827292954701002327653559623563255489751949503028521914759777646054378269025380766334430958333694073168309648950839453592290996108101624685856586702580668182710307897761554812811341847796801882908287851784958440248972502947588724561415524493323091434154471861191579629983866182840262730719080250292500786315475550864569837600770173138656165983621362980207387468569843371761165755111911658997373475053287430747053987625142867315416771499334665638646402603496288891404713289872604970304821029934032391671186024572887195396527766009961885103653204138786009910350727656910308269914010982504266521422279379641661674822320501742795341183334908551242748715107371550539209304652188346535966872273085272523423960520629024327878002349136605637831080497608461962083920767585555706237302478384583186477952930176241283093267394121801091207230001629861122331354601938611330268892789992093610502210843009109032672731275319831485757638241575297676850619726767413813752595887726063918085473870647171357777859300330445755998978559263478583112312204940341241635770646234868959222529141878094192504219567951943984473578225265468246361650911970695009056527283972418623272667081316032455269014803084911436376939353765826470857586174467918197831950352754782331556090429946064302604571522012670657781576133473193503606980568777282494592364950256663860399165234423067655846875257013475157392801150199890233567054784216157385105283706809717057912302046121767957126442330463314920765485445759177380689691665197890982696816434650131070510841089059967659652605568185302085702872799769902737343376746380862997153763044925442545087649955921569161004068896820243724600485479444570865551983930802623978871036095247311431023621261879591538493862154242235815288711469758315573449776737999524946818942829012869692123998882013888380132174740643883921879062638952007411833136392865503652612429)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [48414697880291218617506594930791262723623174379690697278039073,30506001937267399443609462399345707,82949852973043833714656832489778862295997974619181,309095714281007814782937869696682422971242521041009089940547442645366878046945412548134907114878945791716891308434624,6470757480025208128888704628200309065480700121023722451801019537990909,1075146108813831879722354456634878482437963043565068197784500785264177518916878628605594182890822131885339,16552169652234205515710691853182237,1436796787994821138102957583402610271729148498238547266,8807538688945688392059476969749097489909975820887426205969678317752229090962679732092095680599001634915755382,201755385788564625708531572136351617821038901991464878043630092637594164766151,8807596927230666313322292032668770773504436576732532771725867449857509942627276473371294945449132093614433780,102811131229891505199281644704546338585578007609408136224225837647162700143688213918884560071500604927]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 433729583096463499296859042608926682966968869260357199659052195873868214696746793168823603551597379231506089036846196615048428607022123786442037151519384954326898682536401514108895448801947657032384342563611384248860223343452296197839599196249250921276271471647663882013705476305280396606402592776999346214419843497387758470525944499145717470245992546775238609723884219256434755119825436994005321218421810261848998747892310847984356601038706670944017193120230887141176091009769491117365834170028096201877720764348090168701728967756698506413317982524046211553875406439430679946237279828910565690166343495851271472759043145356754435764753306435330330207778214650004578728665653535813556463654599761600658827669145901588846927851613594783896142749077514243300695161903251784096124306943646903905252948092197652983990637012021861114433165692290259802399974838089014460475866186908751540437255091713899674612563884519331421650493417061799524665687185810762322188630864592653123654566862005406440328040500776429053221743275712175666187505348661364395002392614907331136762796557216982455030635450252174983570322382506450964206989637236440656522683030239730315939369824992086543006200570168900361688500353551781188068625752614708051919434341642193173963240994349506842145839828649668192454366127442914218936435575981600878708131458204781596459102106138481909241035930788376060461876088703017222247783235268146006467454252378567123692575852944310154716855823986961514958586376132654501218317106102926515827376661890844140416564888457362796645686119646818284817642863620678194956564597131068814911554210289893482348948034643011791376196764329750567757456549011354194368266385081445957779629608858736563581225795626586545565398383876903408876381707258627460526909371023730459636150898905641733642976224320582146264950495282020857947398386657627920280923113487737326891915970149137332277355606818238243032901097936981405364379892729465798237034591324379499173970721261509309560607625000943359831840061214351284363984105599422970564463594883891361705066847463981085462877597110779987418312645703935769344648097415264663960599374280959038074223823637164590879707769281902994186763168648353884685293600965028497851047888676373555534731914349266405306509509442184471408913427308355952267657751450173806816025314136643365284560359302265228149682077792998472373640728172460954185673852928475642130031264226935517867001738722090256699081143643934065735014151510515693644826484091508683554720246187792928554363483443439305829191552321760913042529190645103812690114769357819009781492525297226632903060005040107292871418807874799521540038405181465902976438238035410839262019241553056790631172407025048935697812942482271724644425602076876117291297889455328874284943007667888340266833156131983992752637260656162697678576)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [187005922834687216906126422245232865428285345540382902345012187763120864299387505583695594,1955679379195920544142012652001614403457476876222134603595610028049089505337157521280398894827,1955679379195920544142012652013132935358725318517219387873511481583968656396592580323839158114,88066134668670826128109628787361542412447418623910,4642581039317519144084135634287671760798866763818329350654397781294801678916095233724005871121095627511015355,1075146109281087196450475086820034873908771453216719107429728267376885169903119691879665698660477212665848,103856659214323476448409724983541893385348454939718951857399807]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 166276088595492676427640756273232075701278274975243555206319216184481113364489241378707389251358522350086610738579058535057839431871324576769675400963790893019321711848001209665199733544746714309719075349574897476033995085684358604363090065442850773034681585717922201159871469375343101149147036644584213687141949247608933130803044145752295215520300186765357190817839765481969002850533071744025478277118678273467089417251350869107724944810459219838449981154823718522991722396244221025374638197182408344132834181171042455731515329757329757111121115341048431580878176063161264990614250581283977558901099402587294648246260568370892861358511757488300824944411616866943989845195009616460940632403119173750552071609537216265708253443381521280576178663643133089755451884004493620673178101686382690782838842746924712266413500442639765653820051100293685761761171620980346964169722769088451775105432082182246054121138259759878614299704983428220042883205025000445220492515314923512269699307834045123646873480890707536674703641764621676300380773604307920513793942749487444708630978054984861122898857513019685537162879598461393494345874696681115549282898715281924187666904745511177108675430084614409384691268352097959496057993043696325654414049183957255950854060186085525829050517881401553890301413693486923390576975023850420982757814117063031683615433845677146447756621188339734517930789351998662401261720294828320951422927298170336704162848849359047512234056143642393811290842322688846271113087143332984805556828849880558018243754564062048808867979244302802170647456350782761604235793358141541512150837021643994075131379787310317554246988304452650878604362771276111230909494721684005389576428692757212045183032466528900880384725694465598103983956235958597757088790346392444431684000256471448876525374275560340240984876851552207323895910359711700001426333615136339607616460297360869684771392977055772746018665132554342723101325510041642295293104542319923800086257799473683707908609087110807781513392293202147358892025132285623986892277151456874267592227732784781066964737315757196410167003140939811290475253951930593436230768173012546855120336903878641170402055719239121258670229699135305050215618600944487926722270394193549224806920346331651475592530868632740663230620218539727440513959540102934285814156597093203456198252926035793597637550293220074048697141008596303083203725504484934514016179101376253618128741159304285063645918890553779993390216511401292200666355833717384205687675532053354916394728094757019529890682407618416965809372877308119852063456732387239628903055389008314255777420874408282864836845862630720044831540744228782270903800082912535142814374419402193217961737665984016950369880528082370621484121162752068277971080273199062980885650981550061)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [238730392968252019548585528806179301171440786562500500631875461113652045388478730981189870,127329380928422850638544537504071265358397062995045427763033554300750988596303095425771851,198944594800929964454552463929098373061011295505580261291471056572394800650939602097940874,7339769014728668436799323275788663409514221204092156249964541165815920903190692884204933070848173161002314132,16020925481335627979781427439244507103689510396053040818003370544672116915414044978063329875569074,2661932833521905676319024004312259927540201107059859485392536762739018074916297782769609380499505649541534800587572778425416249616895]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1548979154663244155239793928426597277495286468263304408783954480938904425126956341416920963013709339066663436878608355587978233040872531745155451795871594975584541889838649168633019040552622579273348238830596911605849207311730500447545886109793878935067784663742627985619886788405120770227141700123943233087257832809685971373464070176473569477625458592752292638044284958088090898163459809278339637332976130581669147178036035324161065560105229413180564628800572801575181092676937724974083250950029335299151900978922172215150158328576827379835415598504170125106573558915205965030206569497205947342477420185733695555233977048164582349668431544123854946472685917368056530763685380160213787233418403786825233007000923329139501865021871733089810909691375622211940723911647751556164359369640534265543397671627208265061158038995214174656804756601279354077856898430409238188340235507437442751737076602446303455907412242551829069602903379186184214854918774243740260659439751667201526347495158741218148637061171017461359884157369391066599959320923627286841172603797105860636393311719138959728946950980886227820271462871508659721554811940071333620511838405002680941204373897031786991113876072607550339407175144919704711378712080134708392673484958867269962949410178109280256832180123050548863401301486000781779822346978272300872053294141819041703564861973137328766306677756299965418503741084966466962014302477103098959590791760957122386748698031939702640131564759594065159685499116567391588693119562256361973680357957423081747222795456738694118018644882064102119861003495895547263184300433400146941440240324299088894127325169413267832282853823452099652347432280882751353810872744691535311757827635351852916269091608793816012774101893229688370788828894471707961457492425886020635347990409648718150767699863904297448205970075463511532284798055203723277690225500070768401693864993508463274717349357277639674714840232932211815707467213792459943550997042440995109758511661377037638585734996161424672030546554643480433448738300750261851118568405286729391422826404948566324791785786789977250083330351070813623952215793199670023868944338679891499006079123251688370386699438214934991394978959716511336890669988059317691761497342226580511803888933126843217507221251327886993046724549818095817398402682860856546848452617025682313700261617705521537778265728579672850286249003610024708485219375671520007595989091691463874317885361239005033992204514952912879730832469973479171619239241023321931107805561904584372510661725166624105509165826284182012468018860589471317990329997348360892006327154504222171568545107842495936501021052919484595101709643434773127338953286119446572907848090838328366267491317625577141839177662474329245382287438987260930827331656519718046315623202567394701893783878568372577834335139920495916)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [29141893672882326605051944434348059225029392890926913580042255548921351484347212999538,103082568404482182625336357575316293714668233285804207174422753429547922693990083868401041957571373952,15239491554432197466035176567848195634763104144762140366110763131358282983618119838593,9906697775182094910767630138318862983153989788326149794693,8411471659402183737921936262995541381608866887264143650800509676653340364473359879075998835256236,137394981068106678619648464628531087781243472096175,60631626768519881330134998736089965067954775798485204219927386932635904993,1022704966155479648704848750339743753215539036854381154900708639806907483384932959707832888301,325619894154076872933397363165216564799419306220635372267017980081724442619450256307202802020489396886462755927959625767766305791]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 36432080387296135831893780110255602045893582489812034937162660590392647632568322400095958852435124634806306602249107063999627854451209289970006990420522473803359764849407210203243154675753861591490062683826762549897701150488094349270090123421555513230900508759055275016935077163479190013661955325498267327634545174157328667433610761461044448513297893191845832580174401895927704191925265359240343670071632224841812468411130085962364471437256617285030498713902381573063785882701957600243970467640159828677019494844296117552972065386930798346957346900309606518431441137999464916851060349846586396717816600694243541194860656555059563494826318464416099662977357996546580699830760035300029119729549956865456845103548045101134675613683016814840575720017941847022808505466579747377169501275154742747178122351998179227484360750291686230167854057130735685048668402901281796455925417529080493790634251026333847244957255718484248683751273498113080995663221896150335384010278645013768547136670933627923115020362432294898343469686404817825359060647083714088075348644939279746759654083564623906682994914887919488333402471054863190562713563458394061074144547701228818182851358420892561675638116771419241011813187621641447060498982832069621758258494199684846251754038037492507299858526108846983863611703383212264214721896706172115861682465217008504980093876342070023163239831199980243938892723580671115935816632602496127666218938521471758084824904384524213008663917606480473144207656876843534939038794127602682836083747656340448873063311173629524656811039816104761126286501802022895356754884200228336282461337883440764901500981687567633107341338747148302202759896116369836076708772794361300074979253552989405862071833182795056441200697986931454540425571519152843952107072807979635923550202909915711414224467784511393926348649693004379774436999298322304473105964348589664304399778445225267813662708497483272935438644016765704608212588384843117794297328893078634064458655886608605276652300738684884928205468605155788582911602856482116027301424609315851400321423034035691409007948986135117764129104006201439379476790931328243433349566006176535618355400188029859738413380788199020593085339723108150248927337731724486531937400344993359835674582852141003982124150327480785822011188129099258517058656162139216885449155085603579488581461390031732656312970788711746599987821271383078394832490893748590199288343922108427356746620424367535847491581797248401821739968868925769803559986172977121359310438888930431821639835973497735404541501897024925542700537572651944297394859871466474837483542193495436727718354009051797990902629709442290816443326651848882386452986033076448931702407380611642536623200204846174610554527234183190409000451313546976285363278102188456371771456201803738897385971646728)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [227086120164860993654276366605678502789403278741379383945568687805770321997255,21410027668951677543650105647554731539956116938,4061291761985669729718520596851655350189779010035035697817690974455113665783147979,206039345756708267262477453722039037391,3557358258239124057923425145190846765101510340132855815353759906693204941166095836,1110793309219824208048722376612511299644894,2744202515452564544063446288928412331814367,927957089696765457423581813619436746958439081156521440,378511650347828437568056794048810715115329805164540726708520332769,25513206811888583559807986382273375390272752587044594361937378,658262088205897957004806783503359279176028130663149750333659950563,340173498571206552171169839081001378750165350474419651243757697134634607947237,3356911620577873315427699169654331523619784014618330806366137976499687,455986130101956482273434711983330380616654146502768320275202284077542566473192,1372160082759132803394319913489798294547947,135594886379373074780509911342221864428,227086120164860992046406493219189794771182175214892240570058957003051994557933,2744202515290453820038947171169822216433134,15239491554431313894147375042163557070635369190062443549748429294935396101147116809711,15239491554431313894147375042163557070635636815343031827416421175352064568898223189488,15239491554431313894147375042163530129679651260849775145256003805823769799459661262321,15239491554431313894147375042163530127487175715720373579064847987148749147780958760434,15239491554431313894147375042163557070635369190062443793216586000929965220481674096115,15239491554431313894147375042163530127487175742950275228387874923998362259529348001268,15239491554431313894147375042163530127487175732059245239275981901358772253405443370485,1140864988662126109633750440805597173827626675396521329691244065904004181804513772530080787958,12549946541001502213712216170333788449632840429558541910291228229126561358108497762087976340401655,74540330442887322835512321162882726142737807158776,40980034533732656394435827931009806334154288585136208909512185,15239491554431313894175353440795459287050432755783881495220421182883886175299901173243,1531975896118347438197292012980198785355571339306236180114066247532870711861260100877351497212,10947956264060819651915949890706616133948068725241816198294210360034662571169279815096293090504190,1022711928802361818764532544952673919082965955208377144390787120356665005203325704790738054655]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 675169368759772046220020784867186635865462202693668696104248361288719278360477097208065538629623022242127655290853726672546381420599101243773659904031786975197442395727494515994494803919703107898082359445606139663598701564929814763521409889730754989843073436471149847875256054545847845192902171807419083416962720690367552457085559317758566281352901916113184973718335430155236086360666685647677154436980716433789551446662471844362086516961648115531696258145324841112356614611361494049432432737204528849427055489673218590751545506677938550217379871613927757883669420910107622923000023503737208666868772745384343235170884533036017407969172169184246759270396287388399852885777393086894540135387765719985032237048360618502483560531407891883690140870594060978113919010967626522755050859480315994046600187787668978637405384326997964596671586613634213198943674827481693241163480949396475968774994554331285606654264838726451505401054896566199200576956633214956692223329150662238360221388305230711361913363166064560965563568142422837375544165381949049246313505596480456382465229109745095421946297073461126044657351348883784092373622034946186214794198823993284602880253809343449765376439261440158292284200270102550164417399337784328306888364375088579634199849772155859082227407718301297686370316726564005425460370020141861824921370771552824928861403150326881275081253391466098924083363569759916376691137760113231730521921524909677015685010569414780171423885673979837489084827640946754292638960970767947657952957039005113555189497138307599993407110803576746137294832116495901148172438466904929184467050179590858059067382611548583473380162242563374754345313970211640601368993555742122654980439924720744963848664109125825727370355392195259003314110074780360818059642344352514513432961456225785307216184342084741746847027748509356631962701669757193098871222113161197602734259763221528974879644536974596379225575790086716585038541227876223527671670376115948559819634102859110987738298316216661868235114692222454730471709549445096516678848845238662735685356475466921955473479313483409174646226495611921754181251447867287702738289771833708241289491997076761808650049483137625863990964352629504362156306342883125369412565563658327709553808045809362659433434873136424794059430522508543668194625799685758332390511951959831349459243014645787659373357451647042864926088452602558423047881862658833152276018079590096453705944842893269887335609108901651016531513691492963537835217375308734899961224973631519389158155950898449534226299706468774267590047398810615436856607615149214099865767173815130844394980407456907578422589249179727359240318888589172889873688520183727624909861559672906258764004828289179434588329752059331623219981995472759687171584776047419153855476984964457401487007667295538810344499236983750038023844407599016122305886928442422582427804621613508991333816680150803422511997)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [27720473652937132818164855129295629244529074122911649427014401336352550909]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 510 s15 11776 (Replay.Compact.unpack 510 11776 1214741924235661310976079334324006579442806542733340037910611458439036236472614519369875561102555424716069362466278000200398796801479438685562980140079124550124709827889397593335960625422085150328889949819752907385761547659924038499463815065547806302694267385978388709307284430631817699156293532667871000831246771519438568872869256304265698736621013585342671597651673535418773095586297360599991378226880972906918507160792961076857139109649843546784949934403106542253768009184337155450865429451558129355415473330168906731594408151190059863395661674441968565868633396827024377247232123061985709027530217406741058210221893802822144569253245665497697824489012453642330261975483690452957110284904357953002128662607724651735695022134640976985368694294170369717023081711627947275182784142773141692676019581077012622143644513067784325165413620313975195490821968432515525198946898263313845910257215298463611950784689799419010318177023953611614823062239295689962776404514297829463898676598352866650798829692999238906048699208915383803781614542220931249222069494672401151791782023223840178283830686962283275267762398241315289307432944725845413202333056698194014631266822211367575992182752396523581468401829483123510987136151415600797512115447831541441748638296339330919747127235778556475910581034271071529487834081761471429202211198866390835967315813505025017985488457219244615776489159897229266020008618375416476598040996882707368032336548915937837420837662723166486192118082248739255625294085790422951457342951532309342873556679032108538228275310099034625513757997683110004937975307603594580569896128570924375615533874120951144016205152194655845945681693425977149802445804009709851913628769146101855370368747380511095730253873938403281151981681052886581244732642644337690769899900830424786665649397088136248563040317157375027041496950126113097332382463331717457906447936753672868269969976820783603967486745420429531344590620225993595760787316339007693609904456132452817436105675510570821013848863926159653495302768464784416287127927799640135581649455856723745770189614882233427021716925570305962350541626855874785264316407532904955346657793662793355159775395339021443851280578557274054642637394614597495325086272434458834070938167115884643789251404654980950239822864287164902410845919006943606293876080082765947822200499303405380424986459302969459891216885743616159520020371921776089691692627789479867259580101692935986920575780146218597957108875309626892837712847196432813372982981487766020933439300365116625727970806289272151999997345761033317890318666187964446534036471191359980237895224872843737708939329819294660937812936117434046482722470179524452755237409966803145258748503450313799149192605177561563520957697517238140154667190693794452125468)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503058265623502055902842855090118575538730727268640667911530961373822984 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))) 12285
  rw [show get s16 12285 = 3618503058265623502055902842855090118575538730727268640667911530961373822984 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503058265623502055902842855090118575538730727268640667911530961373822984)
    (b1 : f 1 = true)
    (b8 : f 8 = false)
    (b13 : f 13 = true)
    (b27 : f 27 = true)
    (b32 : f 32 = true)
    (b38 : f 38 = false)
    (b42 : f 42 = false)
    (b48 : f 48 = false)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b77 : f 77 = true)
    (b96 : f 96 = true)
    (b102 : f 102 = false)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 252 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503058265623502055902842855090118575538730727268640667911530961373822984 < 2^252 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 252, (3618503058265623502055902842855090118575538730727268640667911530961373822984 : Nat).testBit z.val → z.val=3 ∨ z.val=16 ∨ z.val=27 ∨ z.val=55 ∨ z.val=65 ∨ z.val=76 ∨ z.val=84 ∨ z.val=96 ∨ z.val=99 ∨ z.val=112 ∨ z.val=123 ∨ z.val=131 ∨ z.val=155 ∨ z.val=193 ∨ z.val=204 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b13,b27,b32,b38,b42,b48,b49,b56,b61,b65,b77,b96,b102,b112,b113,b125] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have incl : ([0, 12, 48, 31, 60] : List Nat) ⊆ u := by
    intro x hx
    have m : x ∈ ([0,12,48,60,31] : List Nat) := (show ([0, 12, 48, 31, 60]:List Nat) ⊆ [0,12,48,60,31] by decide) hx
    have lt : x < 64 := by simp at hx;omega
    exact Carries.port (has x m) lt h
  have full : ∀ x,x ∈ u ↔ x ∈ ([0, 12, 48, 31, 60]:List Nat) := by
    intro x;refine ⟨?_,fun e => incl e⟩
    intro a;by_contra no
    have b := (List.nodup_cons.mpr ⟨no,show ([0, 12, 48, 31, 60]:List Nat).Nodup by decide⟩).length_le_of_subset
      (show x::[0, 12, 48, 31, 60] ⊆ u from fun y hy => by rcases List.mem_cons.mp hy with rfl|m;exact a;exact incl m)
    simp [h.size] at b
  have hp : Physical u t p := ⟨g,h,ne,fun x hx => (h.ports x).mp (incl ((show CertFive.ports ⊆ [0, 12, 48, 31, 60] by decide) hx))⟩
  have result := Reuse27.last (total t p u) (Reuse27.link (t:=t) (p:=p) (d:=u) hp
    (fun x hx => incl ((show ([0, 12, 48, 31]:List Nat) ⊆ [0, 12, 48, 31, 60] by decide) hx))
    ⟨60,by decide,incl (by decide),fun x hx => (full x).mp hx⟩)
  have b1 : total t p u 1 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 0) (portPin (p:=p) (d:=u) (t:=t) hp 0 0 (incl (by decide)) (by decide))
  have b8 : total t p u 8 = false := by
    have eq : total t p u 8 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b27 : total t p u 27 = true := by
    have eq : total t p u 27 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j5.mpr trivial)
  have b32 : total t p u 32 = true := by
    exact unit27 (f:=total t p u) (x:=slot 31 0) (portPin (p:=p) (d:=u) (t:=t) hp 31 0 (incl (by decide)) (by decide))
  have b38 : total t p u 38 = false := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j2.mp (eq.mp z))
  have b42 : total t p u 42 = false := by
    have eq : total t p u 42 = true ↔ (∃ i, q i = (fun h : Fin 6 => (41 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 41 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 41 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b48 : total t p u 48 = false := by
    have eq : total t p u 48 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j1.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b65 : total t p u 65 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 1) (portPin (p:=p) (d:=u) (t:=t) hp 0 1 (incl (by decide)) (by decide))
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b96 : total t p u 96 = true := by
    exact unit27 (f:=total t p u) (x:=slot 31 1) (portPin (p:=p) (d:=u) (t:=t) hp 31 1 (incl (by decide)) (by decide))
  have b102 : total t p u 102 = false := by
    have eq : total t p u 102 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  exact block27 (total t p u) result b1 b8 b13 b27 b32 b38 b42 b48 b49 b56 b61 b65 b77 b96 b102 b112 b113 b125

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4276483))) (.fork (.fork (leaf 4309251) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4374787)))) (.fork (.fork (.fork (leaf 4399639) (leaf 37933755179011)) (.fork (leaf 11545744547843) (leaf 37934560485379))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 21441080778755) (.fork (leaf 21441483431939) (leaf 21442020302851)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535)) (.fork (leaf 4260103) (leaf 13745036271623))) (.fork (.fork (leaf 22541129293831) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 13745036271621) (leaf 22541129293829))))) (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 22541666230281) (leaf 40133852274697))) (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 18143619719177) (.fork (leaf 57729259741193) (leaf 14844279480323)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 25839664226311) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (leaf 43433863536647))) (.fork (.fork (leaf 43433863667727) (leaf 668530540958600925356459376646)) (.fork (leaf 668530539777937239348428750854) (.fork (leaf 44535522664463) (leaf 61028197326863)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 79720028971023) (leaf 673482905652448238364382035976))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))))) (.fork (.fork (.fork (leaf 673463561658670717739598970888) (leaf 53331750035473)) (.fork (leaf 4227345) (leaf 4260113))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 14844816416771)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 45631544647683)) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229))))) (.fork (.fork (.fork (leaf 48933971894293) (leaf 4325653)) (.fork (leaf 30238650343447) (leaf 30238247673863))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 688339999733990172990103502854) (.fork (leaf 31339772583959) (leaf 48934106112023)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 4325655)) (.fork (leaf 13745439023113) (leaf 18143619751945))) (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472))))) (.fork (.fork (.fork (leaf 693292363247137775041065943048) (leaf 4227353)) (.fork (leaf 4260121) (leaf 4325657))) (.fork (.fork (leaf 4342041) (leaf 85214231765019)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4243739) (leaf 4292891)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (leaf 18143888236565))) (.fork (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524)) (.fork (leaf 4292893) (.fork (leaf 17044242358287) (leaf 34636696870935))))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (.fork (leaf 708149458509379421723259224078) (leaf 4260127)) (.fork (leaf 53328528777241) (.fork (leaf 35736342700049) (leaf 53328528744465)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 70925010083873) (leaf 54428308889603))) (.fork (.fork (leaf 54428443107331) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29140078338053))))) (.fork (.fork (.fork (leaf 55528894341157) (leaf 30239724216359)) (.fork (leaf 25841275035655) (leaf 30239321546759))) (.fork (.fork (leaf 30239724199943) (leaf 56628540203047)) (.fork (leaf 727958917284696619459446849542) (.fork (leaf 727958917284696616160911966214) (leaf 31339772715047)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34638307647527) (leaf 4260135)) (.fork (leaf 4358439) (leaf 57727112241161))) (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)))) (.fork (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 66527500378153) (leaf 4227369))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4374825) (leaf 32438747504683)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 58827026571307) (leaf 95111044505643)) (.fork (leaf 95110776053797) (leaf 95111849812011))) (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613))))) (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (leaf 95115071037477))) (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (.fork (leaf 34637770711055) (leaf 61027123585063)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 96210421866511)) (.fork (leaf 96214717030447) (leaf 747768376060085867642511212558))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))))) (.fork (.fork (.fork (leaf 4210991) (leaf 26941189365801)) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 35737416605713) (.fork (leaf 32439284441139) (leaf 63225610018867)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339772813363) (leaf 64324987412501)) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772))) (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 66528305684533))))) (.fork (.fork (.fork (leaf 4243765) (leaf 34638307680295)) (.fork (leaf 34638307680279) (leaf 34638307581975))) (.fork (.fork (leaf 65425170161703) (leaf 100609542250535)) (.fork (leaf 65425170161687) (.fork (leaf 65424633159703) (leaf 100609005248535)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 58] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 11, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100613300346919) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886))) (.fork (.fork (leaf 767577834835439091427274276902) (leaf 767577832769376733023948816406)) (.fork (leaf 35738356228151) (.fork (leaf 35737953558581) (leaf 31339772813353))))) (.fork (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (.fork (leaf 66524816023607) (leaf 31339772715033)) (.fork (leaf 66524279136297) (.fork (leaf 66524279136281) (leaf 35737953542185)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 31339638497305) (leaf 66524279119913))) (.fork (.fork (leaf 66524279119897) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 66524279021593))))) (.fork (.fork (.fork (leaf 34638576115739) (leaf 67624193450011)) (.fork (leaf 35738222026797) (leaf 33539064504365))) (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 33538661785629) (.fork (leaf 35738356244535) (leaf 35738356244527)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 34638576148527) (leaf 34638307647519))))) (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 787387293610801321311109300254)) (.fork (leaf 4325695) (leaf 4358463))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4292929) (leaf 4325697))) (.fork (.fork (leaf 4358465) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54431396159491))))) (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (leaf 802244386511814693860875452420))) (.fork (.fork (leaf 802244386511814691661852196868) (leaf 48933972287557)) (.fork (leaf 51132995575877) (.fork (leaf 4227397) (leaf 4243781)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391237) (leaf 47834058006599)) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (.fork (leaf 56630687899719) (leaf 44535523123271)) (.fork (leaf 57729259987013) (leaf 57729259986953)))) (.fork (.fork (.fork (leaf 57729259970569) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))) (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 4227401) (leaf 4276553)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 52, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 50033081294923) (leaf 58829174317131))) (.fork (.fork (leaf 44535523156043) (leaf 51132458688581)) (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))))) (.fork (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 53332555735117) (leaf 52232104534087))) (.fork (.fork (leaf 61029271330887) (leaf 52232104501263)) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847))) (.fork (.fork (leaf 44535523156041) (leaf 53331750412365)) (.fork (leaf 44535523155985) (.fork (leaf 53331750412361) (leaf 44535523123217))))) (.fork (.fork (.fork (leaf 53331750412305) (leaf 53331750395977)) (.fork (leaf 44535388905489) (leaf 53331750395921))) (.fork (.fork (leaf 53331750363153) (leaf 836910939368709852820780105746)) (.fork (leaf 4325715) (.fork (leaf 64327672045637) (leaf 64327672045589)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 58, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507588)) (.fork (leaf 53332555800661) (leaf 66528305946709))) (.fork (.fork (leaf 52232641470535) (leaf 65427317907527)) (.fork (leaf 65427317907479) (.fork (leaf 846815667870933741150711365654) (leaf 53332287348821))))) (.fork (.fork (.fork (leaf 48934106603545) (leaf 53332287348809)) (.fork (leaf 66526963769431) (leaf 53332287348761))) (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 59, 11] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (.fork (leaf 66526426767385) (leaf 52233044189211)) (.fork (leaf 67626341195803) (.fork (leaf 53332555817045) (leaf 53332555817037))))) (.fork (.fork (.fork (leaf 53332555767885) (leaf 53332555767837)) (.fork (leaf 53332555702301) (leaf 861672762837914890463374573596))) (.fork (.fork (leaf 4391261) (leaf 53332690034775)) (.fork (leaf 53332690034767) (.fork (leaf 53332690001999) (leaf 69825498701903)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332689936415) (leaf 866625127531762202371785605150)) (.fork (leaf 70927023611999) (leaf 4260191))) (.fork (.fork (leaf 4342111) (leaf 53332690051105)) (.fork (leaf 871577492225609515379708264480) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712))))) (.fork (.fork (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)) (.fork (leaf 871577492225609516479488393296) (leaf 4227425))) (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4366867) (.fork (leaf 4391265) (leaf 124801751228515)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)) (.fork (leaf 4358499) (leaf 57731139264581))) (.fork (.fork (leaf 64328209031237) (leaf 55531981545509)) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4358501) (leaf 57731273482279))))) (.fork (.fork (.fork (leaf 65428391780451) (leaf 65427854876743)) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (.fork (leaf 886434585716887172541300916262) (leaf 4391271)) (.fork (leaf 66527500755017) (.fork (leaf 57731273269289) (leaf 66527500738633)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66527500509225) (leaf 59930564993069)) (.fork (leaf 59930162339885) (leaf 61030076637231))) (.fork (.fork (leaf 61029808201775) (leaf 906244044492249402425136169006)) (.fork (leaf 906244044492249402425136169038) (.fork (leaf 4358511) (leaf 4334095))))) (.fork (.fork (.fork (leaf 65428794531939) (leaf 67627817787491)) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 921101138278638931019851006004) (leaf 4325749)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358517) (leaf 4391285)) (.fork (leaf 66528440377399) (leaf 66528440279095))) (.fork (.fork (leaf 66528440148023) (leaf 65427854778423)) (.fork (leaf 926053502972486242928262037558) (leaf 926053502972490749277473914966)))) (.fork (.fork (.fork (leaf 70927023808631) (leaf 4211063)) (.fork (leaf 4325751) (leaf 4358519))) (.fork (.fork (leaf 4391287) (leaf 70926621139061)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (leaf 4301323))) (.fork (.fork (leaf 4358521) (leaf 4391289)) (.fork (leaf 137997233119323) (.fork (leaf 137996964618331) (leaf 137996964618299))))) (.fork (.fork (.fork (leaf 137996964552795) (leaf 137996964552763)) (.fork (leaf 935920755438411884356153589818) (leaf 4325755))) (.fork (.fork (leaf 4268551) (leaf 4235779)) (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023611969)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926620958785) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523))))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 960700713901814876047806603268)) (.fork (leaf 4424069) (leaf 4473221))) (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 92918464454791)) (.fork (leaf 110510650499207) (leaf 110512261111943))) (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 970595771292620742025836265480))))) (.fork (.fork (.fork (leaf 114912455172233) (leaf 4456841)) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 112711552868493)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 96217938927759)) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)) (.fork (leaf 985452865374135659451705769998) (.fork (leaf 131405532487823) (leaf 4407695))))) (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4538767) (leaf 88520417992841))) (.fork (.fork (leaf 114908697059465) (leaf 114909770817679)) (.fork (leaf 114909770817677) (.fork (leaf 114909770817673) (leaf 114908697010193)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 134704470073493))))) (.fork (.fork (.fork (leaf 1005262323854377006304043515926) (leaf 4456855)) (.fork (leaf 4473239) (leaf 87421711769627))) (.fork (.fork (leaf 120407060602907) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4489627) (leaf 4522395)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 121506840682651) (leaf 88521357615247)) (.fork (leaf 105014032031887) (leaf 1025081454921766890906921844766))) (.fork (.fork (leaf 4489631) (leaf 4522399)) (.fork (leaf 106113677910161) (.fork (leaf 106113677893777) (leaf 1030033819615609697566438064160))))) (.fork (.fork (.fork (leaf 1030033819615609698665949691936) (leaf 1030033819615609698666218192928)) (.fork (leaf 4424097) (leaf 4456865))) (.fork (.fork (leaf 4489633) (leaf 4522401)) (.fork (leaf 4538785) (.fork (leaf 4571553) (leaf 124805778268291)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 100617059377319) (leaf 96218610196615))))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (leaf 1044890913106887354177939357734))) (.fork (.fork (leaf 101717107876007) (leaf 105015642808487)) (.fork (leaf 4456871) (.fork (leaf 4555175) (leaf 101716168335497)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 68] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 128105521160359) (leaf 128104447402121)) (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064))) (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)))) (.fork (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)) (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 97318390292525) (.fork (leaf 103915460059181) (leaf 95119232573485)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (leaf 97318390046765))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421))))) (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (leaf 105015105872015))) (.fork (.fork (leaf 131404458746023) (leaf 105015105871919)) (.fork (leaf 131404458745999) (.fork (leaf 105015105675311) (leaf 131404458745903)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 4407727) (leaf 97318524526761))))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 106114751766697))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 1074605100974796305447552958514) (leaf 101717107974323))) (.fork (.fork (leaf 4571571) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))))) (.fork (.fork (.fork (leaf 136905640845493) (leaf 4473269)) (.fork (leaf 101717107728439) (leaf 100617327796375))) (.fork (.fork (leaf 135801968418983) (leaf 135802505322663)) (.fork (leaf 1084509830362486425114991837238) (.fork (leaf 1084509830362490931463398277174) (leaf 106115288719541)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 81, 73, 121, 25] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [92, 75, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101717107974313) (leaf 136901614297269)) (.fork (leaf 106115288719529) (leaf 136902151184567))) (.fork (.fork (leaf 136901614297257) (leaf 106115288703145)) (.fork (leaf 136902151184565) (.fork (leaf 136901614280873) (leaf 136902151184553))))) (.fork (.fork (.fork (leaf 141303955857593) (leaf 102816351084699)) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (.fork (leaf 106115557187757) (leaf 106115557138605)) (.fork (leaf 106115557073053) (.fork (leaf 140200686117051) (leaf 106115691372719)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 85, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 140200686117039)) (.fork (leaf 140200686117023) (leaf 140200551866543))) (.fork (.fork (leaf 140200551833775) (leaf 141304358510783)) (.fork (leaf 106115691421881) (.fork (leaf 106115691421857) (leaf 141300197744829))))) (.fork (.fork (.fork (leaf 106115691389089) (leaf 141300197744801)) (.fork (leaf 106115557171361) (leaf 141300197695649))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4571585)) (.fork (leaf 4596271) (leaf 124807791796355))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 117111747322053) (.fork (leaf 112713432342661) (leaf 125908377215173))))) (.fork (.fork (.fork (leaf 117111478853765) (leaf 117111747289221)) (.fork (leaf 1119166712108040132263515553860) (leaf 119311307448517))) (.fork (.fork (leaf 4587973) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 118210990497927) (leaf 1124119076506712518494186946630)) (.fork (leaf 114912858284231) (leaf 119311441666247))) (.fork (.fork (leaf 4473287) (leaf 4587975)) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656))))) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129071441495734758279361364040)) (.fork (leaf 132506789224649) (leaf 4473289))) (.fork (.fork (leaf 4587977) (leaf 120410416455883)) (.fork (leaf 129206509478091) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4538827)) (.fork (leaf 4587979) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)))) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839))) (.fork (.fork (leaf 4407759) (leaf 114912858317001)) (.fork (leaf 132505178595533) (.fork (leaf 114912858316945) (leaf 132505178595529)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912858284177) (leaf 132505178595473)) (.fork (leaf 132505178579145) (leaf 114912724066449))) (.fork (.fork (leaf 132505178579089) (leaf 132505178546321)) (.fork (leaf 133605092925651) (.fork (leaf 119311441764563) (leaf 134704470319301))))) (.fork (.fork (.fork (leaf 134705007239381) (leaf 121510599237781)) (.fork (leaf 1158785629216065251710269030484) (leaf 136905641107669))) (.fork (.fork (leaf 4473301) (leaf 1163737994057486516208356474966)) (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 1163737994057491022557568221270) (leaf 119311441764553)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [105, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136903762043093) (leaf 136903762043081)) (.fork (leaf 136903762026697) (leaf 1168690358751333830316596068440))) (.fork (.fork (leaf 4473305) (leaf 121510733373595)) (.fork (leaf 138003542139035) (.fork (leaf 138003407790235) (leaf 121510733455565))))) (.fork (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 4424157)) (.fork (leaf 140202699612375) (leaf 140202699579599))) (.fork (.fork (leaf 140202699579551) (leaf 4563499)) (.fork (leaf 127008962797667) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235))) (.fork (.fork (leaf 4588003) (leaf 134705812644067)) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 4440549) (leaf 131407277777123))))) (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526567)) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 4588007)) (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 128108608430249) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 141303956250857))))) (.fork (.fork (.fork (leaf 131407411962059) (leaf 131407411962027)) (.fork (leaf 138004481728715) (leaf 138004481728683))) (.fork (.fork (leaf 132507057873069) (leaf 130307900154029)) (.fork (leaf 132507057823917) (.fork (leaf 132507057627309) (leaf 140203907735787)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058063) (leaf 140203907735759))) (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 140203773452463) (.fork (leaf 140203773255855) (leaf 141304358904047))))) (.fork (.fork (.fork (leaf 132507192107217) (leaf 132507192074449)) (.fork (leaf 141303419314385) (leaf 1228113899115946189564484649072))) (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424177) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4530727))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 135806129692899) (.fork (leaf 138005018599635) (leaf 138005018599603))))) (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 134706483601589) (leaf 136905641205973))) (.fork (.fork (leaf 136905641074869) (leaf 134705544077493)) (.fork (leaf 140204444672243) (.fork (leaf 136905775538359) (leaf 140204444672215)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440055)) (.fork (leaf 136905775308983) (leaf 140204310421719))) (.fork (.fork (leaf 140204310192311) (leaf 136905775456441)) (.fork (leaf 141303956283625) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))))) (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552))) (.fork (.fork (leaf 4497955) (leaf 140204578857083)) (.fork (leaf 140204578791547) (.fork (leaf 140204578660475) (leaf 140204578398331)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 92] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 140204578889919)) (.fork (leaf 140204578824415) (leaf 140204578824383))) (.fork (.fork (leaf 140204578693311) (leaf 1262776220732490710621275799678)) (.fork (leaf 4407807) (leaf 4432411)))) (.fork (.fork (.fork (leaf 141304358969585) (leaf 141304358969537)) (.fork (leaf 141304358904001) (leaf 141303956250817))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (leaf 1302559))) (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1384489) (leaf 1400875))))) (.fork (.fork (.fork (leaf 1515577) (leaf 1531963)) (.fork (leaf 1548349) (leaf 1564735))) (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 28 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1728595))) (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1876069) (leaf 1892455))))) (.fork (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (leaf 2007157))) (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2089087) (.fork (leaf 2105473) (leaf 137998441078801)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 62 (by decide)),⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138000454344751) (leaf 138003004481621)) (.fork (leaf 9663807499) (leaf 11677319179))) (.fork (.fork (leaf 13422362635) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 138548129792016) (leaf 10200743955))))) (.fork (.fork (.fork (leaf 11677319187) (leaf 16107044883)) (.fork (leaf 16912449555) (leaf 16912638076))) (.fork (.fork (leaf 138548666662936) (leaf 11677319203)) (.fork (leaf 16107044899) (.fork (leaf 16912449571) (leaf 16912769148)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(uniqueC h sub rfl (by decide) 41 60 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩,⟨(jointC h 4 1 61 0 (by decide)),⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 0 22 0 (by decide)),(jointC h 8 0 55 0 (by decide))⟩,⟨(jointC h 8 0 61 0 (by decide)),(jointC h 8 1 61 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 61 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩,⟨(jointC h 16 0 55 0 (by decide)),⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105564391079976) (leaf 113260972589096)) (.fork (leaf 138549740404776) (leaf 105564793733166))) (.fork (.fork (leaf 11677491246) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 131953073193006) (leaf 138550143057966))))) (.fork (.fork (.fork (leaf 113261777895476) (leaf 138550545711156)) (.fork (leaf 113261912113206) (leaf 138550679928886))) (.fork (.fork (leaf 131954281152576) (leaf 138551351017536)) (.fork (leaf 13422362691) (.fork (leaf 16107044931) (leaf 16107724912)))))) :=
  ⟨⟨⟨⟨(jointC h 19 0 31 0 (by decide)),(jointC h 19 0 38 0 (by decide))⟩,⟨(jointC h 19 0 61 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩,⟨(jointC h 22 0 41 0 (by decide)),⟨(jointC h 22 0 55 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩,⟨(jointC h 26 0 38 0 (by decide)),(jointC h 26 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 55 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩,⟨(jointC h 32 0 35 0 (by decide)),⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 138551887888456) (leaf 138552156323916))) (.fork (.fork (leaf 131955220676686) (leaf 138552290541646)) (.fork (leaf 131955623329876) (.fork (leaf 138552693194836) (leaf 138552827412566))))) (.fork (.fork (.fork (leaf 138553498501216) (leaf 136355548954736)) (.fork (leaf 138554572243056) (leaf 138555109113976))) (.fork (.fork (leaf 2236427) (leaf 2301963)) (.fork (leaf 2433035) (.fork (leaf 2629643) (leaf 2695179)))))) :=
  ⟨⟨⟨⟨(jointC h 32 0 61 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩,⟨(jointC h 35 0 61 0 (by decide)),(jointC h 37 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 55 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩,⟨(jointC h 41 0 55 0 (by decide)),⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 47 0 61 0 (by decide)),(jointC h 55 0 59 0 (by decide))⟩,⟨(jointC h 55 0 61 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 0 11 0 (by decide))⟩,⟨(endpointC h 4 0 19 0 (by decide)),⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2727947) (leaf 2891787)) (.fork (leaf 3088395) (leaf 4071435))) (.fork (.fork (leaf 4071563) (leaf 19932512272)) (.fork (leaf 23690608656) (.fork (leaf 25301221392) (leaf 2236435))))) (.fork (.fork (.fork (leaf 2301971) (leaf 2433043)) (.fork (leaf 2629651) (leaf 2695187))) (.fork (.fork (leaf 2891795) (leaf 3088403)) (.fork (leaf 4071443) (.fork (leaf 2236451) (leaf 2236579)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩,⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩,⟨(endpointC h 7 0 47 0 (by decide)),⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 8 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 0 11 0 (by decide)),(endpointC h 8 0 19 0 (by decide))⟩,⟨(endpointC h 8 0 31 0 (by decide)),(endpointC h 8 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 0 47 0 (by decide)),(endpointC h 8 0 59 0 (by decide))⟩,⟨(endpointC h 8 0 55 1 (by decide)),⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2301987) (leaf 2433059)) (.fork (leaf 2629667) (leaf 2695203))) (.fork (.fork (leaf 2891811) (leaf 3088419)) (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 18322096168))))) (.fork (.fork (.fork (leaf 18858967080) (leaf 21543321640)) (.fork (leaf 23690805288) (leaf 25301418024))) (.fork (.fork (leaf 18322145326) (leaf 21543370798)) (.fork (leaf 33354530862) (.fork (leaf 33354580020) (leaf 33354596406)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩,⟨(endpointC h 16 0 55 1 (by decide)),⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 19 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 11 0 (by decide)),(endpointC h 19 0 31 0 (by decide))⟩,⟨(endpointC h 19 0 47 0 (by decide)),(endpointC h 19 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩,⟨(endpointC h 22 0 55 1 (by decide)),⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322292800) (leaf 20335558720)) (.fork (leaf 33354678336) (leaf 2236483))) (.fork (.fork (leaf 2302019) (leaf 2433091)) (.fork (leaf 2629699) (.fork (leaf 2695235) (leaf 2728003))))) (.fork (.fork (.fork (leaf 2891843) (leaf 3088451)) (.fork (leaf 3776707) (leaf 4071491))) (.fork (.fork (leaf 4071619) (leaf 19932971080)) (.fork (leaf 21543583816) (.fork (leaf 18322407502) (leaf 19933020238)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 22 0 (by decide))⟩,⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩,⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩,⟨(endpointC h 35 0 31 0 (by decide)),⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23691116622) (leaf 30133567566)) (.fork (leaf 33354793038) (leaf 18322456660))) (.fork (.fork (leaf 19933069396) (leaf 18322473046)) (.fork (leaf 33354858582) (.fork (leaf 18322686064) (leaf 19933298800))))) (.fork (.fork (.fork (leaf 21543911536) (leaf 28925886576)) (.fork (leaf 17517478012) (leaf 17651695740))) (.fork (.fork (leaf 18322784380) (leaf 18859655292)) (.fork (leaf 19128090748) (.fork (leaf 19933397116) (leaf 20336050300)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 47 0 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩,⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 42 0 7 0 (by decide))⟩,⟨(endpointC h 42 0 55 1 (by decide)),⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 22 1 (by decide))⟩,⟨(endpointC h 61 0 1 0 (by decide)),(endpointC h 61 0 2 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 11 0 (by decide))⟩,⟨(endpointC h 61 0 13 0 (by decide)),⟨(endpointC h 61 0 19 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20738703484) (leaf 20872921212)) (.fork (leaf 21544009852) (leaf 22080880764))) (.fork (.fork (leaf 22349316220) (leaf 22483533948)) (.fork (leaf 22886187132) (.fork (leaf 23020404860) (leaf 23691493500))))) (.fork (.fork (.fork (leaf 24094146684) (leaf 25302106236)) (.fork (leaf 26107412604) (leaf 26912718972))) (.fork (.fork (leaf 28523331708) (leaf 28791767164)) (.fork (leaf 28925984892) (.fork (leaf 29328638076) (leaf 29462855804)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 25 0 (by decide)),(endpointC h 61 0 26 0 (by decide))⟩,⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 35 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 37 0 (by decide)),(endpointC h 61 0 38 0 (by decide))⟩,⟨(endpointC h 61 0 41 0 (by decide)),⟨(endpointC h 61 0 42 0 (by decide)),(endpointC h 61 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 50 0 (by decide)),(endpointC h 61 0 59 0 (by decide))⟩,⟨(endpointC h 61 0 1 1 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 19 1 (by decide)),(endpointC h 61 0 21 1 (by decide))⟩,⟨(endpointC h 61 0 22 1 (by decide)),⟨(endpointC h 61 0 25 1 (by decide)),(endpointC h 61 0 26 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133944444) (leaf 30670815356)) (.fork (leaf 30939250812) (leaf 31073468540))) (.fork (.fork (leaf 31610339452) (leaf 32684081276)) (.fork (leaf 33355169916) (.fork (leaf 33892040828) (leaf 34294694012))))) (.fork (.fork (.fork (leaf 46574649350) (leaf 7586487)) (.fork (leaf 7881631) (leaf 46843117578))) (.fork (.fork (leaf 67116753595) (leaf 46977351692)) (.fork (leaf 69667201725) (.fork (leaf 8799247) (leaf 9094195)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 35 1 (by decide))⟩,⟨(endpointC h 61 0 37 1 (by decide)),(endpointC h 61 0 38 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 42 1 (by decide)),(endpointC h 61 0 50 1 (by decide))⟩,⟨(endpointC h 61 0 55 1 (by decide)),⟨(endpointC h 61 0 59 1 (by decide)),(endpointC h 61 0 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(missingC h 2 (by decide)),(Wedge.Glued.firstC (counters (t:=t) (p:=p) (d:=d)) 2 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 3 1 (by decide) (by decide)),(missingC h 4 (by decide))⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 4 2 (by decide)),(missingC h 5 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 5 3 (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 6 3 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 7 3 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47380054034) (leaf 77050077891)) (.fork (leaf 9700477) (leaf 9995425))) (.fork (.fork (leaf 10290373) (leaf 10585321)) (.fork (leaf 10880269) (.fork (leaf 11175217) (leaf 11470165))))) (.fork (.fork (.fork (leaf 48453926946) (leaf 96514024147)) (.fork (leaf 48588161060) (leaf 99064472277))) (.fork (.fork (leaf 12387781) (leaf 12682729)) (.fork (leaf 48990863402) (.fork (leaf 106447348443) (leaf 13289011)))))) :=
  ⟨⟨⟨⟨(missingC h 8 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 8 4 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 9 4 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 10 4 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 11 4 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 12 4 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 13 4 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 14 4 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 15 4 (by decide) (by decide))⟩⟩⟩⟩,⟨⟨⟨(missingC h 16 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 16 5 (by decide))⟩,⟨(missingC h 17 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 17 6 (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 18 6 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 19 6 (by decide) (by decide))⟩,⟨(missingC h 20 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 20 7 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 21 7 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13583959) (leaf 13878907)) (.fork (leaf 14173855) (leaf 14468803))) (.fork (.fork (leaf 14763751) (leaf 15058699)) (.fork (leaf 50064736314) (.fork (leaf 125911294699) (leaf 50198970428))))) (.fork (.fork (.fork (leaf 128461742829) (leaf 15976315)) (.fork (leaf 16271263) (leaf 50601672770))) (.fork (.fork (leaf 135844618995) (leaf 16877545)) (.fork (leaf 17172493) (.fork (leaf 17467441) (leaf 17762389)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 22 7 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 23 7 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 24 7 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 25 7 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 26 7 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 27 7 (by decide) (by decide))⟩,⟨(missingC h 28 (by decide)),⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 28 8 (by decide)),(missingC h 29 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 29 9 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 30 9 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 31 9 (by decide) (by decide)),(missingC h 32 (by decide))⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 32 10 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 33 10 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 34 10 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 35 10 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 36 10 (by decide) (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18057337) (leaf 18352285)) (.fork (leaf 18647233) (leaf 51675545682))) (.fork (.fork (leaf 155308565251) (leaf 19253515)) (.fork (leaf 19548463) (.fork (leaf 52078248024) (leaf 162691441417))))) (.fork (.fork (.fork (leaf 52212482138) (leaf 165241889547)) (.fork (leaf 20466079) (leaf 20761027))) (.fork (.fork (leaf 21055975) (leaf 21350923)) (.fork (leaf 21645871) (.fork (leaf 53017886822) (leaf 179873407767)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 37 10 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 38 10 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 39 10 (by decide) (by decide)),(missingC h 40 (by decide))⟩⟩,⟨⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 40 11 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 41 11 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 42 11 (by decide) (by decide)),⟨(missingC h 43 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 43 12 (by decide))⟩⟩⟩⟩,⟨⟨⟨(missingC h 44 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 44 13 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 45 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 46 13 (by decide) (by decide))⟩⟩,⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 47 13 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 48 13 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 49 13 (by decide) (by decide)),⟨(missingC h 50 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 50 14 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22252153) (leaf 53286355050)) (.fork (leaf 184840069915) (leaf 22858435))) (.fork (.fork (leaf 53554823278) (leaf 189806732063)) (.fork (leaf 23464717) (.fork (leaf 53823291506) (leaf 194773394211))))) (.fork (.fork (.fork (leaf 24070999) (leaf 24365947)) (.fork (leaf 24660895) (leaf 24955843))) (.fork (.fork (leaf 54494462076) (leaf 206988698413)) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157)))))) :=
  ⟨⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 51 14 (by decide) (by decide)),(missingC h 52 (by decide))⟩,⟨(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 52 15 (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 53 15 (by decide) (by decide))⟩⟩,⟨⟨(missingC h 54 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 54 16 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 55 16 (by decide) (by decide)),⟨(missingC h 56 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 56 17 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 57 17 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 58 17 (by decide) (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 59 17 (by decide) (by decide)),(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 60 17 (by decide) (by decide))⟩⟩,⟨⟨(missingC h 61 (by decide)),(Wedge.Glued.incC (counters (t:=t) (p:=p) (d:=d)) 61 18 (by decide))⟩,⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 62 18 (by decide) (by decide)),⟨(Wedge.Glued.stayC (counters (t:=t) (p:=p) (d:=d)) 63 18 (by decide) (by decide)),(Wedge.Glued.capC h.sh (counters (t:=t) (p:=p) (d:=d)))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4276483))) (.fork (.fork (leaf 4309251) (leaf 4342019)) (.fork (leaf 4366867) (leaf 4374787)))) (.fork (.fork (.fork (leaf 4399639) (leaf 37933755179011)) (.fork (leaf 11545744547843) (leaf 37934560485379))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 21441080778755) (.fork (leaf 21441483431939) (leaf 21442020302851)))))) (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 648721082183211673325238550535)) (.fork (leaf 4260103) (leaf 13745036271623))) (.fork (.fork (leaf 22541129293831) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 13745036271621) (leaf 22541129293829))))) (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 22541666230281) (leaf 40133852274697))) (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 18143619719177) (.fork (leaf 57729259741193) (leaf 14844279480323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 25839664226311) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (leaf 43433863536647))) (.fork (.fork (leaf 43433863667727) (leaf 668530540958600925356459376646)) (.fork (leaf 668530539777937239348428750854) (.fork (leaf 44535522664463) (leaf 61028197326863)))))) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 79720028971023) (leaf 673482905652448238364382035976))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704))))) (.fork (.fork (.fork (leaf 673463561658670717739598970888) (leaf 53331750035473)) (.fork (leaf 4227345) (leaf 4260113))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4374801) (leaf 14844816416771)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 45631544647683)) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 683387635040142859982180859908) (leaf 31339638366229))))) (.fork (.fork (.fork (leaf 48933971894293) (leaf 4325653)) (.fork (leaf 30238650343447) (leaf 30238247673863))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 688339999733990172990103502854) (.fork (leaf 31339772583959) (leaf 48934106112023)))))) (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 4325655)) (.fork (leaf 13745439023113) (leaf 18143619751945))) (.fork (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)) (.fork (leaf 693292364427837482149534138376) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472))))) (.fork (.fork (.fork (leaf 693292363247137775041065943048) (leaf 4227353)) (.fork (leaf 4260121) (leaf 4325657))) (.fork (.fork (leaf 4342041) (leaf 85214231765019)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4243739) (leaf 4292891))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (leaf 18143888236565))) (.fork (.fork (leaf 51129237069845) (leaf 703197093815532109814848192524)) (.fork (leaf 4292893) (.fork (leaf 17044242358287) (leaf 34636696870935))))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (.fork (leaf 708149458509379421723259224078) (leaf 4260127)) (.fork (leaf 53328528777241) (.fork (leaf 35736342700049) (leaf 53328528744465)))))) (.fork (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 70925010083873) (leaf 54428308889603))) (.fork (.fork (leaf 54428443107331) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29140078338053))))) (.fork (.fork (.fork (leaf 55528894341157) (leaf 30239724216359)) (.fork (leaf 25841275035655) (leaf 30239321546759))) (.fork (.fork (leaf 30239724199943) (leaf 56628540203047)) (.fork (leaf 727958917284696619459446849542) (.fork (leaf 727958917284696616160911966214) (leaf 31339772715047))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34638307647527) (leaf 4260135)) (.fork (leaf 4358439) (leaf 57727112241161))) (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)))) (.fork (.fork (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960)) (.fork (leaf 66527500378153) (leaf 4227369))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4374825) (leaf 32438747504683)))))) (.fork (.fork (.fork (.fork (leaf 58827026571307) (leaf 95111044505643)) (.fork (leaf 95110776053797) (leaf 95111849812011))) (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613))))) (.fork (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95110776004621) (leaf 95115071037477))) (.fork (.fork (leaf 95111849811981) (leaf 95115071168557)) (.fork (leaf 95115071037453) (.fork (leaf 34637770711055) (leaf 61027123585063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 96210421866511)) (.fork (leaf 96214717030447) (leaf 747768376060085867642511212558))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))))) (.fork (.fork (.fork (leaf 4210991) (leaf 26941189365801)) (.fork (leaf 35737416622125) (leaf 26941189365777))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 35737416605713) (.fork (leaf 32439284441139) (leaf 63225610018867)))))) (.fork (.fork (.fork (.fork (leaf 31339772813363) (leaf 64324987412501)) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772))) (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 66528305684533))))) (.fork (.fork (.fork (leaf 4243765) (leaf 34638307680295)) (.fork (leaf 34638307680279) (leaf 34638307581975))) (.fork (.fork (leaf 65425170161703) (leaf 100609542250535)) (.fork (leaf 65425170161687) (.fork (leaf 65424633159703) (leaf 100609005248535)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100613300346919) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886))) (.fork (.fork (leaf 767577834835439091427274276902) (leaf 767577832769376733023948816406)) (.fork (leaf 35738356228151) (.fork (leaf 35737953558581) (leaf 31339772813353))))) (.fork (.fork (.fork (leaf 31339772813337) (leaf 66524279136309)) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (.fork (leaf 66524816023607) (leaf 31339772715033)) (.fork (leaf 66524279136297) (.fork (leaf 66524279136281) (leaf 35737953542185)))))) (.fork (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 31339638497305) (leaf 66524279119913))) (.fork (.fork (leaf 66524279119897) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 66524279021593))))) (.fork (.fork (.fork (leaf 34638576115739) (leaf 67624193450011)) (.fork (leaf 35738222026797) (leaf 33539064504365))) (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 33538661785629) (.fork (leaf 35738356244535) (leaf 35738356244527))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356211759)) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 34638576148527) (leaf 34638307647519))))) (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 787387293610801321311109300254)) (.fork (leaf 4325695) (leaf 4358463))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)))))) (.fork (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4292929) (leaf 4325697))) (.fork (.fork (leaf 4358465) (leaf 4399639)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54431396159491))))) (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (leaf 802244386511814693860875452420))) (.fork (.fork (leaf 802244386511814691661852196868) (leaf 48933972287557)) (.fork (leaf 51132995575877) (.fork (leaf 4227397) (leaf 4243781)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4391237) (leaf 47834058006599)) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (.fork (leaf 56630687899719) (leaf 44535523123271)) (.fork (leaf 57729259987013) (leaf 57729259986953)))) (.fork (.fork (.fork (leaf 57729259970569) (leaf 812149115899509319876720754696)) (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888))) (.fork (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208)) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 4227401) (leaf 4276553)))))) (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 50033081294923) (leaf 58829174317131))) (.fork (.fork (leaf 44535523156043) (leaf 51132458688581)) (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))))) (.fork (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 53332555735117) (leaf 52232104534087))) (.fork (.fork (leaf 61029271330887) (leaf 52232104501263)) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358))))))) (.fork (.fork (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847))) (.fork (.fork (leaf 44535523156041) (leaf 53331750412365)) (.fork (leaf 44535523155985) (.fork (leaf 53331750412361) (leaf 44535523123217))))) (.fork (.fork (.fork (leaf 53331750412305) (leaf 53331750395977)) (.fork (leaf 44535388905489) (leaf 53331750395921))) (.fork (.fork (leaf 53331750363153) (leaf 836910939368709852820780105746)) (.fork (leaf 4325715) (.fork (leaf 64327672045637) (leaf 64327672045589)))))) (.fork (.fork (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507588)) (.fork (leaf 53332555800661) (leaf 66528305946709))) (.fork (.fork (leaf 52232641470535) (leaf 65427317907527)) (.fork (leaf 65427317907479) (.fork (leaf 846815667870933741150711365654) (leaf 53332287348821))))) (.fork (.fork (.fork (leaf 48934106603545) (leaf 53332287348809)) (.fork (leaf 66526963769431) (leaf 53332287348761))) (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (.fork (leaf 66526426767385) (leaf 52233044189211)) (.fork (leaf 67626341195803) (.fork (leaf 53332555817045) (leaf 53332555817037))))) (.fork (.fork (.fork (leaf 53332555767885) (leaf 53332555767837)) (.fork (leaf 53332555702301) (leaf 861672762837914890463374573596))) (.fork (.fork (leaf 4391261) (leaf 53332690034775)) (.fork (leaf 53332690034767) (.fork (leaf 53332690001999) (leaf 69825498701903)))))) (.fork (.fork (.fork (.fork (leaf 53332689936415) (leaf 866625127531762202371785605150)) (.fork (leaf 70927023611999) (leaf 4260191))) (.fork (.fork (leaf 4342111) (leaf 53332690051105)) (.fork (leaf 871577492225609515379708264480) (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712))))) (.fork (.fork (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)) (.fork (leaf 871577492225609516479488393296) (leaf 4227425))) (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4366867) (.fork (leaf 4391265) (leaf 124801751228515))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124801751244899) (leaf 876496006111077417330701516834)) (.fork (leaf 4358499) (leaf 57731139264581))) (.fork (.fork (leaf 64328209031237) (leaf 55531981545509)) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4358501) (leaf 57731273482279))))) (.fork (.fork (.fork (leaf 65428391780451) (leaf 65427854876743)) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (.fork (leaf 886434585716887172541300916262) (leaf 4391271)) (.fork (leaf 66527500755017) (.fork (leaf 57731273269289) (leaf 66527500738633)))))) (.fork (.fork (.fork (.fork (leaf 66527500509225) (leaf 59930564993069)) (.fork (leaf 59930162339885) (leaf 61030076637231))) (.fork (.fork (leaf 61029808201775) (leaf 906244044492249402425136169006)) (.fork (leaf 906244044492249402425136169038) (.fork (leaf 4358511) (leaf 4334095))))) (.fork (.fork (.fork (leaf 65428794531939) (leaf 67627817787491)) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 921101138278638931019851006004) (leaf 4325749))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358517) (leaf 4391285)) (.fork (leaf 66528440377399) (leaf 66528440279095))) (.fork (.fork (leaf 66528440148023) (leaf 65427854778423)) (.fork (leaf 926053502972486242928262037558) (leaf 926053502972490749277473914966)))) (.fork (.fork (.fork (leaf 70927023808631) (leaf 4211063)) (.fork (leaf 4325751) (leaf 4358519))) (.fork (.fork (leaf 4391287) (leaf 70926621139061)) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)))))) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104)) (.fork (leaf 931005867666333557036501762136) (leaf 4301323))) (.fork (.fork (leaf 4358521) (leaf 4391289)) (.fork (leaf 137997233119323) (.fork (leaf 137996964618331) (leaf 137996964618299))))) (.fork (.fork (.fork (leaf 137996964552795) (leaf 137996964552763)) (.fork (leaf 935920755438411884356153589818) (leaf 4325755))) (.fork (.fork (leaf 4268551) (leaf 4235779)) (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023611969))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926620958785) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4571523))))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 960700713901814876047806603268)) (.fork (leaf 4424069) (leaf 4473221))) (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 92918464454791)) (.fork (leaf 110510650499207) (leaf 110512261111943))) (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 970595771292620742025836265480))))) (.fork (.fork (.fork (leaf 114912455172233) (leaf 4456841)) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 95117487743109) (.fork (leaf 95118293082253) (leaf 112711552868493)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 96217938927759)) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)) (.fork (leaf 985452865374135659451705769998) (.fork (leaf 131405532487823) (leaf 4407695))))) (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4538767) (leaf 88520417992841))) (.fork (.fork (leaf 114908697059465) (leaf 114909770817679)) (.fork (leaf 114909770817677) (.fork (leaf 114909770817673) (leaf 114908697010193)))))) (.fork (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 134704470073493))))) (.fork (.fork (.fork (leaf 1005262323854377006304043515926) (leaf 4456855)) (.fork (leaf 4473239) (leaf 87421711769627))) (.fork (.fork (leaf 120407060602907) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4489627) (leaf 4522395))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121506840682651) (leaf 88521357615247)) (.fork (leaf 105014032031887) (leaf 1025081454921766890906921844766))) (.fork (.fork (leaf 4489631) (leaf 4522399)) (.fork (leaf 106113677910161) (.fork (leaf 106113677893777) (leaf 1030033819615609697566438064160))))) (.fork (.fork (.fork (leaf 1030033819615609698665949691936) (leaf 1030033819615609698666218192928)) (.fork (leaf 4424097) (leaf 4456865))) (.fork (.fork (leaf 4489633) (leaf 4522401)) (.fork (leaf 4538785) (.fork (leaf 4571553) (leaf 124805778268291)))))) (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 100617059377319) (leaf 96218610196615))))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (leaf 1044890913106887354177939357734))) (.fork (.fork (leaf 101717107876007) (leaf 105015642808487)) (.fork (leaf 4456871) (.fork (leaf 4555175) (leaf 101716168335497))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128105521160359) (leaf 128104447402121)) (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064))) (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)))) (.fork (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)) (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 97318390292525) (.fork (leaf 103915460059181) (leaf 95119232573485)))))) (.fork (.fork (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (leaf 97318390046765))) (.fork (.fork (leaf 130304007577645) (leaf 103915460010029)) (.fork (leaf 95118829920301) (.fork (leaf 130303739076653) (leaf 103915459813421))))) (.fork (.fork (.fork (leaf 130304812884013) (leaf 130303738880045)) (.fork (leaf 1059748007188411278803332268172) (leaf 105015105872015))) (.fork (.fork (leaf 131404458746023) (leaf 105015105871919)) (.fork (leaf 131404458745999) (.fork (leaf 105015105675311) (leaf 131404458745903))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 4407727) (leaf 97318524526761))))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 106114751766697))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297)))))) (.fork (.fork (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 1074605100974796305447552958514) (leaf 101717107974323))) (.fork (.fork (leaf 4571571) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))))) (.fork (.fork (.fork (leaf 136905640845493) (leaf 4473269)) (.fork (leaf 101717107728439) (leaf 100617327796375))) (.fork (.fork (leaf 135801968418983) (leaf 135802505322663)) (.fork (leaf 1084509830362486425114991837238) (.fork (leaf 1084509830362490931463398277174) (leaf 106115288719541)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101717107974313) (leaf 136901614297269)) (.fork (leaf 106115288719529) (leaf 136902151184567))) (.fork (.fork (leaf 136901614297257) (leaf 106115288703145)) (.fork (leaf 136902151184565) (.fork (leaf 136901614280873) (leaf 136902151184553))))) (.fork (.fork (.fork (leaf 141303955857593) (leaf 102816351084699)) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (.fork (leaf 106115557187757) (leaf 106115557138605)) (.fork (leaf 106115557073053) (.fork (leaf 140200686117051) (leaf 106115691372719)))))) (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 140200686117039)) (.fork (leaf 140200686117023) (leaf 140200551866543))) (.fork (.fork (leaf 140200551833775) (leaf 141304358510783)) (.fork (leaf 106115691421881) (.fork (leaf 106115691421857) (leaf 141300197744829))))) (.fork (.fork (.fork (leaf 106115691389089) (leaf 141300197744801)) (.fork (leaf 106115557171361) (leaf 141300197695649))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4571585)) (.fork (leaf 4596271) (leaf 124807791796355))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 117111747322053) (.fork (leaf 112713432342661) (leaf 125908377215173))))) (.fork (.fork (.fork (leaf 117111478853765) (leaf 117111747289221)) (.fork (leaf 1119166712108040132263515553860) (leaf 119311307448517))) (.fork (.fork (leaf 4587973) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))))) (.fork (.fork (.fork (.fork (leaf 118210990497927) (leaf 1124119076506712518494186946630)) (.fork (leaf 114912858284231) (leaf 119311441666247))) (.fork (.fork (leaf 4473287) (leaf 4587975)) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656))))) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 1129071441495734758279361364040)) (.fork (leaf 132506789224649) (leaf 4473289))) (.fork (.fork (leaf 4587977) (leaf 120410416455883)) (.fork (leaf 129206509478091) (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4538827)) (.fork (leaf 4587979) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)))) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839))) (.fork (.fork (leaf 4407759) (leaf 114912858317001)) (.fork (leaf 132505178595533) (.fork (leaf 114912858316945) (leaf 132505178595529)))))) (.fork (.fork (.fork (.fork (leaf 114912858284177) (leaf 132505178595473)) (.fork (leaf 132505178579145) (leaf 114912724066449))) (.fork (.fork (leaf 132505178579089) (leaf 132505178546321)) (.fork (leaf 133605092925651) (.fork (leaf 119311441764563) (leaf 134704470319301))))) (.fork (.fork (.fork (leaf 134705007239381) (leaf 121510599237781)) (.fork (leaf 1158785629216065251710269030484) (leaf 136905641107669))) (.fork (.fork (leaf 4473301) (leaf 1163737994057486516208356474966)) (.fork (leaf 1163737994057491022556762914902) (.fork (leaf 1163737994057491022557568221270) (leaf 119311441764553))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043093) (leaf 136903762043081)) (.fork (leaf 136903762026697) (leaf 1168690358751333830316596068440))) (.fork (.fork (leaf 4473305) (leaf 121510733373595)) (.fork (leaf 138003542139035) (.fork (leaf 138003407790235) (leaf 121510733455565))))) (.fork (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 4424157)) (.fork (leaf 140202699612375) (leaf 140202699579599))) (.fork (.fork (leaf 140202699579551) (leaf 4563499)) (.fork (leaf 127008962797667) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))))) (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235))) (.fork (.fork (leaf 4588003) (leaf 134705812644067)) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 4440549) (leaf 131407277777123))))) (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526567)) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 4588007)) (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789404841)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108608430249) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 141303956250857))))) (.fork (.fork (.fork (leaf 131407411962059) (leaf 131407411962027)) (.fork (leaf 138004481728715) (leaf 138004481728683))) (.fork (.fork (leaf 132507057873069) (leaf 130307900154029)) (.fork (leaf 132507057823917) (.fork (leaf 132507057627309) (leaf 140203907735787)))))) (.fork (.fork (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058063) (leaf 140203907735759))) (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 140203773452463) (.fork (leaf 140203773255855) (leaf 141304358904047))))) (.fork (.fork (.fork (leaf 132507192107217) (leaf 132507192074449)) (.fork (leaf 141303419314385) (leaf 1228113899115946189564484649072))) (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424177) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4530727))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 135806129692899) (.fork (leaf 138005018599635) (leaf 138005018599603))))) (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 134706483601589) (leaf 136905641205973))) (.fork (.fork (leaf 136905641074869) (leaf 134705544077493)) (.fork (leaf 140204444672243) (.fork (leaf 136905775538359) (leaf 140204444672215)))))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440055)) (.fork (leaf 136905775308983) (leaf 140204310421719))) (.fork (.fork (leaf 140204310192311) (leaf 136905775456441)) (.fork (leaf 141303956283625) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928))))) (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552))) (.fork (.fork (leaf 4497955) (leaf 140204578857083)) (.fork (leaf 140204578791547) (.fork (leaf 140204578660475) (leaf 140204578398331)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 140204578889919)) (.fork (leaf 140204578824415) (leaf 140204578824383))) (.fork (.fork (leaf 140204578693311) (leaf 1262776220732490710621275799678)) (.fork (leaf 4407807) (leaf 4432411)))) (.fork (.fork (.fork (leaf 141304358969585) (leaf 141304358969537)) (.fork (leaf 141304358904001) (leaf 141303956250817))) (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))))) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (leaf 1302559))) (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1384489) (leaf 1400875))))) (.fork (.fork (.fork (leaf 1515577) (leaf 1531963)) (.fork (leaf 1548349) (leaf 1564735))) (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1728595))) (.fork (.fork (leaf 1777753) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1876069) (leaf 1892455))))) (.fork (.fork (.fork (leaf 1908841) (leaf 1941613)) (.fork (leaf 1957999) (leaf 2007157))) (.fork (.fork (leaf 2023543) (leaf 2039929)) (.fork (leaf 2089087) (.fork (leaf 2105473) (leaf 137998441078801)))))) (.fork (.fork (.fork (.fork (leaf 138000454344751) (leaf 138003004481621)) (.fork (leaf 9663807499) (leaf 11677319179))) (.fork (.fork (leaf 13422362635) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 138548129792016) (leaf 10200743955))))) (.fork (.fork (.fork (leaf 11677319187) (leaf 16107044883)) (.fork (leaf 16912449555) (leaf 16912638076))) (.fork (.fork (leaf 138548666662936) (leaf 11677319203)) (.fork (leaf 16107044899) (.fork (leaf 16912449571) (leaf 16912769148)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105564391079976) (leaf 113260972589096)) (.fork (leaf 138549740404776) (leaf 105564793733166))) (.fork (.fork (leaf 11677491246) (leaf 113261375242286)) (.fork (leaf 116559910174766) (.fork (leaf 131953073193006) (leaf 138550143057966))))) (.fork (.fork (.fork (leaf 113261777895476) (leaf 138550545711156)) (.fork (leaf 113261912113206) (leaf 138550679928886))) (.fork (.fork (leaf 131954281152576) (leaf 138551351017536)) (.fork (leaf 13422362691) (.fork (leaf 16107044931) (leaf 16107724912)))))) (.fork (.fork (.fork (.fork (leaf 16912449603) (leaf 16913031292)) (.fork (leaf 138551887888456) (leaf 138552156323916))) (.fork (.fork (leaf 131955220676686) (leaf 138552290541646)) (.fork (leaf 131955623329876) (.fork (leaf 138552693194836) (leaf 138552827412566))))) (.fork (.fork (.fork (leaf 138553498501216) (leaf 136355548954736)) (.fork (leaf 138554572243056) (leaf 138555109113976))) (.fork (.fork (leaf 2236427) (leaf 2301963)) (.fork (leaf 2433035) (.fork (leaf 2629643) (leaf 2695179))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2727947) (leaf 2891787)) (.fork (leaf 3088395) (leaf 4071435))) (.fork (.fork (leaf 4071563) (leaf 19932512272)) (.fork (leaf 23690608656) (.fork (leaf 25301221392) (leaf 2236435))))) (.fork (.fork (.fork (leaf 2301971) (leaf 2433043)) (.fork (leaf 2629651) (leaf 2695187))) (.fork (.fork (leaf 2891795) (leaf 3088403)) (.fork (leaf 4071443) (.fork (leaf 2236451) (leaf 2236579)))))) (.fork (.fork (.fork (.fork (leaf 2301987) (leaf 2433059)) (.fork (leaf 2629667) (leaf 2695203))) (.fork (.fork (leaf 2891811) (leaf 3088419)) (.fork (leaf 4071459) (.fork (leaf 4071587) (leaf 18322096168))))) (.fork (.fork (.fork (leaf 18858967080) (leaf 21543321640)) (.fork (leaf 23690805288) (leaf 25301418024))) (.fork (.fork (leaf 18322145326) (leaf 21543370798)) (.fork (leaf 33354530862) (.fork (leaf 33354580020) (leaf 33354596406))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 18322292800) (leaf 20335558720)) (.fork (leaf 33354678336) (leaf 2236483))) (.fork (.fork (leaf 2302019) (leaf 2433091)) (.fork (leaf 2629699) (.fork (leaf 2695235) (leaf 2728003))))) (.fork (.fork (.fork (leaf 2891843) (leaf 3088451)) (.fork (leaf 3776707) (leaf 4071491))) (.fork (.fork (leaf 4071619) (leaf 19932971080)) (.fork (leaf 21543583816) (.fork (leaf 18322407502) (leaf 19933020238)))))) (.fork (.fork (.fork (.fork (leaf 23691116622) (leaf 30133567566)) (.fork (leaf 33354793038) (leaf 18322456660))) (.fork (.fork (leaf 19933069396) (leaf 18322473046)) (.fork (leaf 33354858582) (.fork (leaf 18322686064) (leaf 19933298800))))) (.fork (.fork (.fork (leaf 21543911536) (leaf 28925886576)) (.fork (leaf 17517478012) (leaf 17651695740))) (.fork (.fork (leaf 18322784380) (leaf 18859655292)) (.fork (leaf 19128090748) (.fork (leaf 19933397116) (leaf 20336050300))))))) (.fork (.fork (.fork (.fork (.fork (leaf 20738703484) (leaf 20872921212)) (.fork (leaf 21544009852) (leaf 22080880764))) (.fork (.fork (leaf 22349316220) (leaf 22483533948)) (.fork (leaf 22886187132) (.fork (leaf 23020404860) (leaf 23691493500))))) (.fork (.fork (.fork (leaf 24094146684) (leaf 25302106236)) (.fork (leaf 26107412604) (leaf 26912718972))) (.fork (.fork (leaf 28523331708) (leaf 28791767164)) (.fork (leaf 28925984892) (.fork (leaf 29328638076) (leaf 29462855804)))))) (.fork (.fork (.fork (.fork (leaf 30133944444) (leaf 30670815356)) (.fork (leaf 30939250812) (leaf 31073468540))) (.fork (.fork (leaf 31610339452) (leaf 32684081276)) (.fork (leaf 33355169916) (.fork (leaf 33892040828) (leaf 34294694012))))) (.fork (.fork (.fork (leaf 46574649350) (leaf 7586487)) (.fork (leaf 7881631) (leaf 46843117578))) (.fork (.fork (leaf 67116753595) (leaf 46977351692)) (.fork (leaf 69667201725) (.fork (leaf 8799247) (leaf 9094195)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47380054034) (leaf 77050077891)) (.fork (leaf 9700477) (leaf 9995425))) (.fork (.fork (leaf 10290373) (leaf 10585321)) (.fork (leaf 10880269) (.fork (leaf 11175217) (leaf 11470165))))) (.fork (.fork (.fork (leaf 48453926946) (leaf 96514024147)) (.fork (leaf 48588161060) (leaf 99064472277))) (.fork (.fork (leaf 12387781) (leaf 12682729)) (.fork (leaf 48990863402) (.fork (leaf 106447348443) (leaf 13289011)))))) (.fork (.fork (.fork (.fork (leaf 13583959) (leaf 13878907)) (.fork (leaf 14173855) (leaf 14468803))) (.fork (.fork (leaf 14763751) (leaf 15058699)) (.fork (leaf 50064736314) (.fork (leaf 125911294699) (leaf 50198970428))))) (.fork (.fork (.fork (leaf 128461742829) (leaf 15976315)) (.fork (leaf 16271263) (leaf 50601672770))) (.fork (.fork (leaf 135844618995) (leaf 16877545)) (.fork (leaf 17172493) (.fork (leaf 17467441) (leaf 17762389))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18057337) (leaf 18352285)) (.fork (leaf 18647233) (leaf 51675545682))) (.fork (.fork (leaf 155308565251) (leaf 19253515)) (.fork (leaf 19548463) (.fork (leaf 52078248024) (leaf 162691441417))))) (.fork (.fork (.fork (leaf 52212482138) (leaf 165241889547)) (.fork (leaf 20466079) (leaf 20761027))) (.fork (.fork (leaf 21055975) (leaf 21350923)) (.fork (leaf 21645871) (.fork (leaf 53017886822) (leaf 179873407767)))))) (.fork (.fork (.fork (.fork (leaf 22252153) (leaf 53286355050)) (.fork (leaf 184840069915) (leaf 22858435))) (.fork (.fork (leaf 53554823278) (leaf 189806732063)) (.fork (leaf 23464717) (.fork (leaf 53823291506) (leaf 194773394211))))) (.fork (.fork (.fork (leaf 24070999) (leaf 24365947)) (.fork (leaf 24660895) (leaf 24955843))) (.fork (.fork (leaf 54494462076) (leaf 206988698413)) (.fork (leaf 25562125) (.fork (leaf 25857073) (leaf 3157))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348547,26611551472501694385986224773140486,186104251986542214890497141950568992775,186104251986539797038821883895200616456,22717804197570936019325552790081549,43567507215594198805125342282715151,42512821916204311943080085215842320,180786690887057399296261375476134842388,32886730854116157514563312765433374896712696565785,4496476306026850073976747790362,2177945403340812686520137377560824216293404,22068687851214777970012097658523680,281815159094122286975633414628268478500,233962301564917945434038904101108486182,36348613619248819020206102291976234,204715716399240931661029344854877540396,180781498580256658232740009300354928686,43567269502090665129625028923592752,186104251986542214742670987781759832114,196739373710084838569004015051107209267,180786691055414826934773596026428461108,180786691055414826935007800800579948598,180786691055417244786286724495748370488,3169205089899514502266808700985,204715715240452891677689824394535899194,145237708859,299849024472097775554695231,24989711405599679413259709092335684,139865002058,310731571538922934552498259,3288099320137791868688260272212,3288099321908733349556975439957,1484759985806680735895459857299617038740705919328587863,2991094064391856910206391095385,304677643984648196863725659,233962301564917945434128989302559871068,310731127754063919785185374,2341300881777161219535163002824500014649439,233962301564954213651349200758264303714,2206991148294064896001969964121238533673771585601999573091,3169281252668872079474821173349,1677031139817766893050037790876274155720806,25962752021863400093065534578921577,36348613611995264012430942070116460,200727545010068634460472869235045372014,1644360053834124851057981014944967000494191,196739374185455023761037313553412001905,265862232723678548598829126245079847029,204715715834702797636837746145349111929,3169205088866370713557492830332,2177964678688214697677821434983189379027069,34401264525765547754731697400451199,26936109646286007343011323707789441,186104252075671479867369263687937560709,43162096766047774152942870219264134,186104251986539797038821883895201075335,2308641084901010426155525582032168899842185,2341300877964058310528334680080217579884682,43242750948432238402841872903016588,180786690857339584946068513693184037005,1807715528375983369304425462182405211590800,329669314608361220000863092695000158353,285804709538530755002259443106014761106,3149471794041146863022618120339,4199373111202938668743448072340,34401432955729768821830085427597462,3723878398533908730527130325150,204715715329584574506237204186199101600,1505441481507866366797620023461,297767842154862020708585894520412967079,212690516010896621932307325074059301034,50624482917374825577117024631034283305277406995734014407348396,2700651025758472944734267859712008238141614,32454242362093741088905258800255153,2911758290802637286683556647090,2341300877963929563555027474510490168103091,25962752089568706389893164498194613,754363580306989335672810803021516055676202065160179895,40242836246231324739646833957540024,334986145461866096401557601740264313018,25962682735907564155164629111148732,297767761025218770251015761027040022719,754354809512866131716417206616317990087034840102604993,2341300881777161219535163002771723456516290,149533593795,36348603640774365979220955191316677,34887794776707811614253449079099591,25962752089563983807211123655053513,22068687848796335998934887491473611,41657524977320113908159717963498964063937754140880,2795589178279578608735842149644263346977369473755260227793,285803329997958016003047179914728378578,34401314102605517420796239815282901,35374632025900666463176820036079831,329669314529129430118844100839923421404,329669314529127012267078770800868200669,44542568424457712653901311507501279,329669314667782341886975683652945973473,329669314529127007691781828566540882146,957920064979232636976704988630423006101575012922626277,1807715528375983369304425462184607456071913,38133366589275718217158620500136171,32941129103497330688016873319960812,24016036850396227171037260188618992,32453915510860388584745727925981425,180789044280418483373714350468254404853,329668097554835392831448998308226797815,40242826342711010456606833787801849,4199313873395037688543783948540,364893531433318695317189810527848501503,2911758290802529200292499755264,3704068939758483449699226030338,35537218114064400044272287634624771,24502874109260193320881697697501445,233962301564917944991317048545599983879,24502874146735860711267074377715976,754359194017756354329787078464950736952285780021285132,1644360053834124834132871930343378427253005,297767842768886324675532517439380132114,200734117808355358642840545602935656724,3723869935167475475813290905877,24015571422417713554258430401974552,329669314667782341886543331485206188314,26936099741556029352577140663914782,1481004570367263352856031381048371540398367,265862475865002157194043504385235357985,754350425007888804793213646610518458368510330698928421,1644360053834124834132871930343372253204774,180786690887057403723516010550748516647,289791419692923541869961864077247123753,1807715528375983369304425462182401990365483,281815158995077412869076046160164294956,25962752096817538833002882751959343,4199373112531194322840518398258,2115496342393144,297997406522,346857443644,375853191485,415586488639,464447705409,493442273602,533175570756,572371931462,591701643591,611031355720,699624689996,798422176081,6621326672269650,42837340469862738669863241236418904,364228917673139742095077090018683916638,366887373664709573840884704139244605791,44461359499843887198057040104984928,45110475893359959425771834543509859,45434994447018386152554990564086116,52284005576271794533,50950777357775343974,42338843729609691495,49617549139278893416,138791063913,138793423210,41944676733798531495709248820711787,139865526637,42269195287456958222492404841288046,42269433000960491897992718200410479,145240330608,145236660593,145238626674,145238757747,359576619450179031825574582286727123316,359576619687892536539913765307702710645,362235075441748863571382196407287812471,44218049870799285927118155486925176,1255007116998648201488961914,43672071948643078523,45005300166602592636,48284320920782442877,140938350974,140939399551,42593713841115384949275560861864320,142011306369,142012092802,42918232394773811676058716882440579,143087669636,143085310341,143086883206,143085048199,143087604104,43242988661935772078342186262139273,144158790026,144159576459,147385979276,147385389453,147386438030,147386044815,147386569104,147384406418,148461097363,367551987424888527062997424648409190804,44867086978116139380684467528077717,44867007691916920606535985130705302,149532217751,149531627928,150607008153,150605959578,150606549403,372868899408028190554612652889530569116,174747574417108054380957,37114030440820314527,42269848960903835281478738002481568,167493437809288859307717168816780906913,42188739131948003989034980151103906,167493600068568106667903728027558973859,42513475589652959781402306807206308,167495384920639827629739691174061805989,42188976845453308407842385458303398,43163225779453746131677400647471527,43487764142570948211683791339721128,167501388513913947975489988836631712169,43811946032154885476094455557788074,44542112777886345611356556604084651,167498630502384936122017563281205629356,44461240662433752828473741698601389,44785759216092179555256897719177646,167501875925639862725580610421598851503,44218069680258061298283212308615600,45435034065935641765066899723588017,167502687717267732912241755258331795890,1784581263813488405508067763,29871279061379387828,2314155410628328609527173558,34401264526974030852492955592593847,25963197756440607443559670334099896,2363088258262086410022587359308556619289017,26936753373896771997326899487871418,37159692081219635016118158491750843,2931508511770125558515583160764,26936753365434291260024493385879997,2931520601028285667213412929982,32291636424574613711617968346075583,3169281252668908119266956415424,3169281252668872081673844429249,4437086614293784211702045217218,4437010451524426632295009489347,4437086614293820249297304687044,3723878398533908730527935631813,3723878398533872701730916667846,3723878398533908756916214698439,3723869935610413541557664485832,3723878398533908756920510714313,3624840776211147409582806471114,3624840776211147409582807519691,2674044787859293618926168248780,4516285764802221305012859179469,4516285765982939033117443494350,4516285765982939033116906623439,3941811461496542637806823084496,3941850147122770305940413682129,3307908780684068547398021353938,3307889435804919377075756274131,3307908778618033211142551572948,3307908780684086572792720855509,4674761435005335321266384277974,2753282622960706511864854680023,3466384448673483194015612342744,3704068939906147500674024935897,2733473164185317259833700913626,4991683760158784831759117455835,4991683760158820860556136419804,2931567749578026538715247284701,2931509719957967308410813944286,3248480404358026903089242706399,3248480404358026903088705835488,3446574989898129970780940669409,3347527697054273456135469601250,4714380351965818014969986159075,3882383085170482968103345066468,4991675297235325671585865273829,4991683760158820886948710453734,4991683760158820886944415486439,4991683760158820886948711502312,5051104882929962842485103202793,4516285765982812925730270482922,4516285765982939033117445460459,4575714142308998702820923478508,215350837716757361801984392577199215085,3288099321908733349558586053102,4555885338949590164649665761775,4555904681762703998716461060592,4555904683533645479585176228337,215350837716757361802056450171237143026,4575714142308998702819847901683,4199373110022220940639400628724,4199373111202938668743985861109,4120135278462438790265752261110,4120135278462438794664872776183,280485769175771770241790212776003834360,3684259480983130226464554357241,4120135278462438794663798772218,4437086614293820240499064181243,4437086614293820249297305211388,4437086614293820249295157203453,3169281252668908119269104423422,3307908780684086572791647113727]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 5004689601138336045311896552427292038449409792704038654468433251976336218674138639692093716013428698626927760132469936522414163629992923996803597372259277239863202347935950822862513870306195150495318935614572513207216437186521995217309665697383163174943361962255615547198783485441070922648401105743283028497557253071782141476079284856988301243222759744204967180354266125698961113544951375876806477935423175330461581957503074050015731389497111881756385027376136219493140621138419283076467635886630831871590542631011098742815299397688459205029729097099930071385547841796401529223541473432620507455943451382928094320196444029048836537263062285536716517242712955773580664251334510755520628320064753382987236775758893265614904937518151916292783141578751211286043712021996069064474569882541268085318457718887645624357487734280525686787298821183236711971623513357319738858878495167594453137320585380950834536968877737357441592220407697390782333988231782730719761567261037636055531822466591728027845158177003065634598911584108742186941004210267324123002362702996075206004242814201279354307949169266397878963926421685310018600900470423942204410928531187070056049776805437894407210638652585293122411185509744706220982223572299540974648809302707673000777334220032694416686200445479717401223425773409499540834762664110538055602614897992288805391727359974669449458980698678314170672471139928606612083080526304620594526228941834134347871354764209590539591859030970445273802121467390868337643837043876937347822345721435719327709274456591397020488925315970376677450830986127241958016415267053283322904464630241071679014426717641498439819791992302031291333257661649158510376457349617927922242350390302154242892909886552559574725675333402815796545827669892642021862768334600706175606015348960038533106840886306518386253948720149319411081659047668492864776148519535114996044847643665807849048453383842199980760021798662946122377941805810613598268319644019458731769651771400081462196542013466236810439254485848023807503197606347283839177200049026066711539256943714197344875141650852829000614291787106935040699669713382365819291868748998627370380311284601619971316025778463718641159650514961208542059347708567429378678818821067194767055238891267256306051995409925284175599050817049326817342153558938281569309491951131747177407568036032838128170885177578930953523898980971428913207446709264034451956640363006316464995351226120418088570086102274314920247346068792394244663745684979459258517690824941117691792965071179008168292308903389762669267118828298208795707009097247699716237766963778845542580364668416832151978817116169071907546402834044837435788116860022044838766254445687598042328245471152268870397610441495042994038650686923650168824948080150759547115748958688179546052779302490017266584316771225750729614746973574679665601998311682028672076042082871514421321289079007398077327163257726119135118556800587001466479715508766310376714467261515371876875889907363713771704047572278045243718118891787392631694650910656307582178429614156620219189761960723802802143296388004114738743287458340252947053656132601178610677888724160116058746728374727313400552278427691966818532581323981998180151213828686476935800154301820339148295858773600998474796736082610328299448158376986262669082743762234523580026071635076057313613478376206342416425587133769662299907546665421224271700120927854412697830825410814592458844108750943250217450635135786992192782906598929087972532935317020514416855441227141320948515349505588898024173163494314807973749180299594550279689231876278717638897631231322261849449769647158993678450634090784107934552475192111197772135217865881257360237550628288032437015382192814372739249829496969642867580618130910653191131186758865724267679319108685463955124483664420221749407903126294622176940668480699242662531520306541498146756779933557726049560525403472374588437005172606981190219947020679724345483011930215227039693270263203549950989444108236179901446835669854535336708122147163486112310110543200385966139511334165201300290886747814790392863157034750450029066854473199928182818141846065715514787347148276248366319199230913739181629018622799054349635117147262307037277243300582574372995006424789661227425874160219894676254493742659788867780581656401132143296290136468610024479502451174610994469563894503749033299286636502892548094)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2674006099871630507778622296578,4555904683533591429792578015747,4555904683533645479586786841092,2931567749578026538715785073159,2931567748397308810611199840777,3248480404358026903089244672522,3248461060364195340917863092747,3248480403177309174984658391564,24014927634359034497631122274652687,28559851265248772635984480359682576,36348613611995264012428742509990417,281816538684205374286563181400411247122,220665883688486002845391156710414389779,34401432955729768767786889899151892,36348613544294680262278551577203221,3169272794910591342927906902550,329669314667782337311174340452933964311,36348603640773628055414814773613080,4437085405367964597072870511129,4199373111055364716153771659802,2931530272877618485211369181724,24015403004544226530929624579445277,34401264525766285732600836907078174,220665883688486002845391156707193164319,329669314667782341886975677055876207136,40891863459700451220893261931188769,28559851265248772581947881634042402,36348613619248818930118715507741219,754350425007888804793213765458806858863089866888385060,116933601584033242607104381085009596091044570010149,4549711394572603867728902718383357571207631399,35374939035030261663501614721929770,354244615838900883189965544579389297196,3724019843887875384250965168685,92083256831993846490030831274660794850807193145903,34401264525766285750615235419705906,24015403025096113002293316307948084,285803330275256584802972368094839116341,108163253709872121097190598311940256327146248868410,5796875657428084449431003784232917345688172809172927061581793805472321,7239232804119049745371730425634590856876680098575943128531986326590027,30506011840787713996911619969028684,37484418632984506334753980345160270,50624703596732710265112618263796155238288601334319262392521299,2983765290179405879533736452543422752723541,37321812696675042628810070742700631,372203474579307724337596985681841820249,3479275619725248328983523385117586881175982683,297767842154864437379453350276672950879,163707363415856724000925370810305104239307542401634,212690516020761455292052988652118086243,1341079759840499971006083916684386130050996685400183396,157122042436485520159703673733862617460938336801381,2700651025758472939899007879572004011414118,1937304864022783765156811261900865477808467485381319823975,2989207810069971162606565849394205813510760,36348613619248818930129712503493227,3054542024518791347591533774021105310110317,904041075565377921909525143115272847847696676619227759,92084728773755022908915212091900692158203463340661,92084862550995648721897836726678556756870822761078,92084773446030799646838260720298616123962456674936,233962301564917944105729211220783796858,26936109651121710621469840138179197,3054542023950636290681429926095602449257087,204715715834672574343773432228915319427,233962301257902770176704795057203450500,348265037206907844846912664000298029704,8141586134879372922817173994998779313848241154857617166989,4516285765982921018718397141649,3288099320875715681430851162770,43486476661956663344217073532375699,233962301564917944991317059540984763029,32453885830526723783090145503744663,34238985495089327422093531833012888,3010985880984756167358117976344336118190746,372204042546194121397460360335843201693,24014927625896553688260121381278367,265862476172013705378482625205320028832,34401264547527393225536329593557666,1481023850745019875295676635358312045744803,180786690887019922300633359198328099493,36348613619248819020208301852234406,36348613619248819020188510105637543,3666789717468756055520180534594975302442822852179804280407148453794476,5268825141150053860269454463661,7405832655303098032860191660972618321080153553078332101295,41378651200962255605622576806564528,32453915510860388548444251754894001,37321971167507623768772758745551538,2931567749430452586125570871988,36348603708474949747400941826478775,24015571422418008684149211246236344,212690516020829156466243086382749717178,36348613544294680244259755021210299,233962301564946960096377471987784618684,233962301564917944548577176378059788989,6179746449874856632377844199900909518799882481691428524735,5051104882929818621716259115712,2901980534962489597410538748409165874565825,4516285765835455165716335203011,297767842154857183824535649307485180612,1677031148742631301095789977472634523882182,2700651025271695116664775025046064295482058,4199393671353677495840956224204,1742442458414731581779862038066639269794515,108163253709872121097190618865302575331717933470422,2931567749430542671314674815703,2931530272730134617810258924250,6179746449874856637831666098589994797168032443488852841181,180786690877146625427060645501893612256,70713415545545460784008519118240854196401973908633625456546534,27098388734991847698855393933857512,40891873363221060201438896029602538,40242836246231619401088478442164973,2931567750906282192812317610734,36348613611995263976402144514282224,22068687851214777970012093631697649,34319877384939780754012693474677491,3248480403915305045320213467893,1742442458415276285070030045950112242635514,329669314667782341886561350289278374651,116932263533857540553692416912386727294233739727616,1484762178059136712309389044516303180361157172960596742,3049094187148236516265884678856758157972231,200732819238771281090624943554426344203,40891804032532165086738498650346252,3248480404358008888690196353806,88431287059663199562113333663126607758584455467791,44867176101329992963947236874851089,397739251164516792961962772,2991152096374000095274051375894,1030085803425866628615685378841,11683460271360928952060639893885724,11240795298959860601965833106436535297798705949,52093929536524157817634,2337505251030925999026462626597,86177518374,2880193821956183153950332951007476836307751,218001829662727834747198721987784577832,7405832655303098032851550218666524904986062293192180732716,34888101785837554388561591849423661,233962301555014424824607943539160552239,289791500574969112473386972039515607856,180791640716103037802978328794078909234,26611551483382321910427464744833843,233962301564917944400877120798183134004,34401432955729768821830085965386551,329669314608361218967827416766899295033,269408099157023010857464874322448136472502234062623549,362234832558000212017263669949102101311,3836087548218650282393803440915119821295817537,3307889435804919377075757355843,25962128096455789640779783964758853,285803329829580036330057194135986017095,36997502145959058812132676432302920,36347989618887069809970807240135498,121319087369427989526499044688662689905019254313804,4437085413632196007489959269197,99639967436954155279560344552999197373611961957568040608994129,200727545634048443732645679314963469139,2700651024622628291532537856485110651982676,41378651200962255659665772335010646,181245383063859461870383145730450198027520330601305,12163225700840232273124575825084766439910154088270047646563,186112365584253710502917707556035236710,24015403000916416018380011912565607,26611551471292030570492455897830249,3169205089899388377286107468651,180786690857339584946068513695331816300,24015571384941013092152927922164590,2700651025758472939898859693068292361458545,19982861651988822005305422273829230809980506995,34401432955731096933360196986868596,24014917728420868575359661779751797,186112365584253715520954559344517845879,877110178063228910823677028420314276625794020487827351708916355964,1644360053833817841928238240636792017687421,186112365584253710650491660146248520574,36348613544293647100473243922862976,3723877189608053087101741962114,24016086405474498940258565040116612,24015403015424706445376282910921606,4437078158896686718790319641483,2700651024622568841397317967286723029668752,1287202962679106736687261877917840783126101621098419089,1524632498866206437547954952149249011487635,25962752021862366931282223063634837,24015571422416532836517127920325528,353584464743682867896637870471059149721,34401432907372293315395946845311901,3723878398533908730527935533983,181246185890695916327758966363132915085447773197218,24014917718748576448615305640973219,196739779833647096794409754901029819301,329668746621658105445370254809787536295,24014927625896258540359344638301097,4437085412451604391172205089707,329669314667782341886993695853505942445,206045106139284562441307294615890334639,24015095995414188626730668753359792,25962742186043669632272908510729137,25962752089563983933305310782460850,297767842590622959166011719239675057075,22124778546456907211651537655579851583191946168,25963197680277837977869680838185914,329669314529129430709572300759698510781,329669314667782341887047811617607127998,269408099157033899893044085076450046244453651451057088,186112365584253710650473645747202167747,37321961263987309521768161523143621,24503042582760059558288850816504774,32453885800303577860326058170487754,2700651024622608484488219725413194954970059,116932263533857540553524040141639520911905914098639,2700651025758472939898860269590617316037584,26936099727048771907200412662764498,36348613611995264102518327780742099,24015403004542750683297541253534677,329669314667782337606862684192157209558,354245183993957794326849152608494523352,180789044280397931634582743388680098778,1524632498866206396442411031896805045703645,85508105368150102447628187303475393256966192436191,289791906767859638938543304787067802593,4437085413632196022885269640162,329669314529122172874523561740882940899,43484089617517742749910672974078077134029203805159,181245382982185712283525437601411127642498677511144,4555904683533627465186666746858,163707095806951563424863613256766459896982276576237,1377018815095212671564847581162046186099149934054970350,212690516010925636152086164764332397551,329669314529091949433362871076364227568,351586159847331051444157930458828608497,40891873370475058345392004471755765,6253336173601333798580968969486533119197025778808425124854,34401432944848993723449451261203447,200727545634117359588183657859957330936,212686864563100137711684613937781183481,12489789430711962898691434463324683757865407482,359053624936848659371365373,41946726762503588085444481770427390,41946805990666102349782075314377727]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 79420796264703159117179111895741063503614917091606102566623857424585672131229786574486784498353764675166715997755366653057010931369441488080583143322702361859712546139682433220046655853803307914124789630234356737900134054885881867853864133379165078983642571286542544407989830777427840340695143326325375872540190017501329987797546575298424243990710550060412654249169464063854320743086924321750502069586582910152784822248628185993378135351052448259300641152765492130239541794486021803780884083834371730483719051013471165829719122830918179255714550465725295535400880460039834409384493898560250080333417883631373673445569120729091791522336521497981046871651680313799185941793545810417586358693810728190953331202113345602762057738404333968086046773962759436164010544632975019761966692862677974387231171586464917309750027383983002217311561210238820767615451358624097849377635946572394682290440860676165999014645848045672314817859924150609659571039515137894550723992915632980229066629193373140409799015701244963159037275840034960159413967107396777096499656300483924631239688279807509232220893468270488252656879369157141219898363146903446429549808488762395590082238166377750459130834282872329051516065372414766783882063573746030325880053299333466243358902672269291624856484579212854376547970060435810535100187533780083995494360297684708424455403670207614178953972382282205346275617144091881300604360921792397936822159970547105919916243081828220703358528203355557365994229246117299433922263451066352174823746029401235660648666101922934153162661383801401859192767919698538035173408294935123714813545631682716698395313125624538213764296706016879755236506712718243811567506149638508918518086751364479240541119045081115076702652964692974581125522865870317062935114036871508157179583981630901625083178322716535828840809489188512311733111979542021082175863380092126586947166410721981564591059780944043045649832785647789357876053271514022783666008435746882982874185168163679683789254492611539362678021588998306606195670849128124131274649424063020556620953369185045999538638145117272091975627594379629278181902113765710205750017207514943432808373554185594453344923253482112285054329567423489188965178027629734958554351412921855242700026753978667611215003237711197860621226519292142827826528377377512604776179529441192093252196870591313159938735488846990143974704040793241121615136551244196077196201118149590063746326374093935340874874115860996153390597789757308939136718690304207829283014616782239044766408208183588505703815848873455536997047427190257516763394379073833076228832887683312932779339993005043891313966577665417163760234752680963236079415735089611086607345629712976186519504701714261705546262633576810587840033794810907265448221355540256378775083008546699368774434587929115334428865575310301845318386693264654074289449046999930111239897155613241032404784065157752654877637565442599540303602101955924635135708128027735421892004508714627798501523647661852610804544191026576438060541745661227216306278977996920414519968622174684962336519799527256413469905278099878259463307729838610891925442042069118518042273445884744896580170652460505280810812575968301299659926399931203510987562826230041490796160787829529063333280955657881955341339381090496399415505725103079173543455247354648821900366308019951736136843949597713013601239449240707122512107580326422451436535574920716252279926173183985720834373777581076181923423889969625499146292330656853285079059600209270782241029172277511908608871572139586625158773730403049600976827932580415472051530826530325610993229547157831245592191484531662556082996480438444156569704122816132629902528568183364039819041595009909087389321980521111269859741170696408104651715057627386605945019891429300387236102330491965697196543438654822483385016016019760794915535371941830377200986380953952490583199607337351019135518823049292045253211759607843819684727799381267374564725034700186046421756423417966012290242198518272210674082358452201354485433418)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [233962301564917944991317048532981879812,1393964077189935845054017558618799544210442,4199393671353677495840957207566,24015403004542750683273349849846799,181237622399093168855743941990355930557599825957905,167502038204720104756529083238304879635,25962752021862366931282220647486486,30506011840789780320504644432991255,24015403000915973224453653729416216,196739779833645886687998519554443842586,1524632498866206397653107738942510337823772,2931567749135250637747737105437,1524632498866206408533440079418987611690015,1524632498866206437548103048514997416825889,329669314529122173021520912824122381347,22068687851210498055109441380160548,1481023850745009971775362352316112852751397,269408099156919562359302658182893868680965111221949481,2700651025271695116663889076865795320353835,181245383063859461870531700954049100557894309811244,233962301564954213651187057966533350445,181246186805370930926867942350519935138301413332017,40891873363218994166107038874833970,92083256755770595812883541092527299330994591372340,35537218121318102842192608975623225,396258745804447006292667968722012533611632607879777255232276740675461762520124,36348603698803543262561294213354557,2931588303825807262225699214398,24015403025095965428340726094664768,40242836246231619959596413208761410,22124778550444591446594294754788921208657581123,22124778550444591446594293426587290517248578630,36348613544294975410161736666747978,17841908445161171953006299367780495452797408331,26286993318060046896767398479762508,92083792115220801366359102228858259138560774771790,6179674606471889070949570614438102606697529294125233214544,40891873370475057822970041060332625,180786690877146625427060645504041391186,41378651200961074599653096927499347,233962301564954213651349200745378911319,196739779833667648680917156190166488152,4991683760158820860555331114076,24015403025095670316473141196264542,36348613544294975410161705796277343,24014927624687332720740317417149537,92083792142456683973587307149743086726520095249507,196731666463761302207653806505839793252,212690516020761456177622804980816680037,2700651024622628262514628836976443153355879,40242836246230291289558373325345896,233962301564917944991317063940371911786,8043350799936638727592340128559071832689072716861935981677,34888101768912445249696905691370606,196734181581587359190634474882099352690,3169243775968373949579543352438,12163171762295429529514670897309625116203947358614199899257,2700650360657697179471860376453654129316987,34401353716686922271041619294884988,30506011840787713996911622384948352,40242766921589419978316412020593796,265862475835275876673440246468148991111,26611551471292030678585444024489096,30505942510100885079679265815663757,354244615838900884223001227105633670286,25151990551133297450350774944732308,5620277838513471104152997434859958932336874645,40891804032532165068693313815286934,35374939035030261663501588951110807,35537218121317955232211248051066009,28559851265248772599962280142050459,351586728002387962581041538487933834397,40891873363221060687869446086890654,297767842768886324823232579614715319458,30505942510100884917547477791118499,3005541365061370187397388296592048323957925,13248014767462003996386473166297070361550886065,180786691055414826935007816193742738610,36348613619248819020190705639199923,297767842768956450637517797513793377460,15701096787155582820706168320362609457326724280,1617189302668701670595478008669225584006337,265862476172035466043487901105787507909,927990703253169466154378442547320940739615716728247496,6359095869060519113,5062059176377816266,1426203646406363384273394832588,32291319492581300620417374741435598,22392612161006119100650665973748944,23853123972658047252902510973785298,21905457970150020451226353882207443,36835133924360283479665662222243028,26936753379942138965160792841163989,4199373111055454801342875604182,26936753379942138965160789619938519,4437086614293694133112160031960,4437086614293658086721343984858,24016086405474351366305971874010331,3169281252668745956693143196893,186112365584253710650491660146248914142,186112365584253710650491660145711650015,186112365584253710650491638155479094496,186112365584253705927692809721606313185,186112365584253710650437616950720074978,36348613619248818930112118437975267,32453915507237153225034192329905380,5546268806876909395149768037607,5427397541800995218319548552424,5189555874714732338171133433065,5348137943378281918468561474794,5149944211604387308210647143659,5149915193842761513585971795180,5467011623058127387116320527597,5397713584015876623325587444975,5159816296010221388152397010160,28559851265248772473837299709252849,22068687852418981315028874801878259,3248480405686318590380841637108,28559851265248772509870494774727925,24015403025097441167866622859056375,184769669206811952199750694872654386424,20446610168748161147707222080230649,20445897028229885302797323232220410,20445896999212123640973902074778875,20445897059669336607606599421465852,20447105434236783802763886139938045,20445897001630270464141534842557694,92084862730672714473234492934260305258058386117887,35374988619123491063346348387079425,22124647882680307497095562130999490022926095618,1742442458415038590910637794005344580048131,181245115454917082018488752111769658049402578048260,754363580306989335007061059558211771195289048732013829,19983776343622017019636671540078572498660529414,5308116408388396331776202835703656451886126343,7258737057122080703489258609868433478887656885885727773961,14274088619335996136739946431877354068587582730,163706025371154781616953599482190788302644208735499,110356576607101797108096330946540970069349691233548,32886730854128785505061630166314469766647735489807,32886730854130114733037608041558843518106111939856,32887310717063413337113088666322112093838343509265,116932263533857536659232071598319016421005533418770,1484762177746926299468461386946955825161184173786305811,904032306555553959089378864863612351303845885512193300,12163081962518817783149456122162540424337363116729341318423,64284780507416733102381972952256372545248815596332550434592024,447606166683197760683615782468577704922341420401486074406953391387,5926750304832951580,40288301559726196495645,27422946905149825990960751887619358,44867176101329992963947234995574047,1372169386949346168217570119713749303432480,6179773386811445075262088781458794800256097912710598890785,993845969037969559076463646693601009167681156938831138,110355506171332270396523925940045996997198638978340,107872386159347065404812297706829627713147262336835170689193254,40323965901572368797620515268138280,233962301257901561250759077438902244650,212690516010896621932307325074059072811,13247584645229734153762334567582469939475354932,13248014767462003996388895297598939119025755455,981873342138933371906910622617085846730924689570501952,24989711405600417246976269611570499,43486654931369753568252011012920645,329669314529129429675545782333893776711,2341300881452642676757216262563222372422984,47371851284030664316243,25962445012733657300747364502115668,26611551472500956498200064340235605,30506011840789337598651277476894039,1269208223814202153998182059735265650070074797178819928,26611551490636024402067829469484377,25962752021863399894898354881598810,24015571384942783979584009139688795,1524632498866206437545889078891999907812702,25962752089563983933311912147686751,25962682735907564281265417603781984,330042799899376876561470818,304680153228277177519576421,22123727756501697594951416270574621084828964198,304680743416115494377624935,10385623761770341198625959405950313,36835133924360283479665671080613226,304674839449082445487805803,82955769196,304680743343917162851341677,2896563935017990779398043879188531699062126,304680153228400322821887344,304684875630925183625598321,304681924332030569331692914,304684876135253575100405107,304684875630788844183754100,304684875630911989486065013,304680153120190786462684534,304681628967930617632527737,304683990151172052455134586,22123733203014302838767016481433842769497298303,2177974650575431425949696433935590112105856,2177974647330245900247975314054124210230658,303084430005717963307719608188052837763,70713415545555692187499661325444753926600854592661455034914180,2700651025515084031903576546831313643378053,22123733203014302838805702550887771830382630278,167501876311915843854933376769248859527,12132977521493746355425041868187851863735145864,92084773527703884619529689950133077192996951594377,2177974645302004910865046447649219955627402,181237622399093168855743940781430110942978704315787,22123733201019568329974085239486027768168584590,2700651025515083994427171791086146845808015,2504645722414349682292978100974275852113297,2700650360901086094715385201532068266644882,7185240484478954024699622166926231015307130064562773208846592857183635,2700651025758552178941706838402279394416020,34401264526974473574346326309705110,2989207810069763191098260230557455146685848,22123711415636600998724170117346890128497710489,957909102869360972214468936833057843474824200190170522,180786691055417244639073092862415738267,12163225703032797015808861617732748542942081257566648047005,4516285765540217175348414256543,24015403004543193477223899436586401,36348603698803543262541502466758050,2874765256281929142365813836708087888942499,3169272794910591327533938546085,33752148201164298551842643976754599,116933333969616434252208668891460359412122296522152,23728934877907250036687133182407866278515840426,107878785860725721356684802164015007404298054191409409411880365,117298709378933205351488482333051681814652668450225,7847263242607742227210763747446380634049648053007063193014,329668097535028352202810854116779627960,22123727756501697594921192681857994428166575546,1287202231928277182200142455520274339261030427176408509,22123733201019568329936608095851713336457958847,4516285765835365080527230211521,4437085405367838472092169278915,107670341809546853618302233613796605289538512444531212737058255,353584464634741726735062828236680893906,3941850151993125098955074541013,329669233399488593970904145081876878806,2700650360008570948939381839642366060172759,25962752021863252519119547878774233,354247699230681711719838945666519897562,285803329829580036327895253007712359900,12489789430711962809550080080646434338296272349,40891873370475058345429388405020126,329669314667782341738987399898625218015,204715715834702798374653448307358864864,22123733201019568329975294165305642397343290849,1341088528850547213558008641410430381845010186761573860,2700648366815703502100707351843498396882407,1481023850745019897055898432343699773167080,1486468365370321746775119955514709009077739,186112365584283939109202818237003470316,36348603698803543136440712900679150,20447105414891166189249900288087536,26611551472500808888218682208196082,1524632498866206397651336869530230776370676,4922357907851473458932661786102,93547479541407729577191784874431894551053083547127,167500578049527070769899166919892047352,20447006362761438534693826219873785,20447006377269433813784914374825466,20447006377268548370069376316347899,20447006377269433921871305431717372,167501795112952788819752311604031919613,20447006377269286239832324698412542,1370957237054382751711597798307469018393708814160762367]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 16225817199019141308410015348741208300829605233139872249181814160336988492386996609415904134976042871590320363960931756614930620957652586550250850958843262844549041272049361785178330046464685846960419189477875154640458974430654016691142149099741822893360696946039609487471093506763340084980588796806609347034978887434265630221624852800175487638040076289248550309371990722856751906311761477298443069334763897529371282035170606852592344436987219300751630674473199191062322346516293127881184224322393660983702847398253510259373606799136785491964912373559870817902720937435313533193168837111909897838046931996107421185327390187961808603955698805739696001672768402933608995198800378541691262609318266380600948498061071657154876982797373298558594229025939792119478879782891323887852277865981715388499935093747331972519604093662504115133103105191021832212702851472316584559286270197587735799481292208356902665674217549713788598902210264938985186752582004582237526881233294169141704758760111270923895166513516056339443506210277974641860497800550600257082748293946259400306882060415250283714714579468831191109999324939219135430316340136589724322264729803984485937295531433419023922561338667804264509326212240828032181263835756010118165398143228934024661028491688340907135867497540125372781389767487691413459656904931828845977298852863672624298030058640172993895105212694591880194944451724141295334602577793886513952199100065221588495455102246689604572431826634940343047539783690788114540178219765732167382525670897322634762911638696458332439253293961390261137633457726091866833674171755158089837301189196266483789576011575958278132341409410255030765179861118795349084138144361650139106827370844907358245988390121588707460239746282993188125068897016216333291575236918036452977356525013555988987542691575764065577181361727116229866646458723153332130137915140890534927500442106207796841526004325397387862240292277790732188391507922377852855593306535088282961192249208587945281771370893229056965665795088864228381642755753134197327491798060435388347369474780502109890763981073305487735602138637791206345912086607073171450987312902002443126368122181593301079625829687978089616276527583034778867312325506818140887190848342289184983272064210156482825432097010959689634650843131083162425617667639586884802543817577511056780306271563625814582845642273626266179059689817421673441052792774523804660689457066934987923228369962804644430433656207605295324545551978249575159754916745382020821326066315828753770929743593385510557809054273270324493471427712923656600901095508971270781503841723879169060303759712547466644171826105483433745780065374883066412553008209491426664288682124390684023209993174611527092394139671805689554793164323986811271803708811719283266463539936600567094119939670819746322359476725360349127277416439860547025504192591944153088351620195676603568127722684497939742901159354369785935236508105383873030726066899965553445285139228933801480732740034812602192105999720939286862915298887899620885304687437542506435028209903634950221012215685693398794396645193019940000733695737022408722744637015412983086851106285774991186694907683926565030723425228400473334634250210345469317938184709928128448808590331657455498195401539460919821545677275806260316154031580847373346062795193394704757032046321115027137285300109609521467644978784875536397716374796886514288043308519229226712937216708176017665821749648425553731584427658514494056520857360542490206388560962254186288676644775130186172457934923856609201840195826261381183251941744215215831190003966746252522935792264039570573584021986243681105736717785322530669647980609147948987306238204542515542630424372686420716454978020443217565823570658648138033588783102357860008940985531333642871035840955276749709064176802725173805279816310088026510429176203733126709796901946057111365821403365273041566964330223802914267779143078590902406387801539907932179205021920739023427635730945053596188868979860195224995889329881612933857915289235021538636535494642292967203705180582525310702543520099296940065644403644124120194331588297291248520593352453449892613517357875436)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [167501876242591202540990276461815797248,196739779833645886687998519554444137985,181453658516003892809472141470023652867,2332272365078760568650063032623286636505284394936688860052414529639946,754352616100586246172508275563965397725168127697262112,196735561092470088985931060166139614755,24989711411647997950219589423765030,22123733203014302838805705059644965854881650215,25151990495518135063633940775212584,766340950351282204969978311206607451845228256108779057,59462887177474831057326117932109752288025749664495735056471617,50622790796820235344283929992644282106903740035093832879150661,1372169388653326091840809323926851637646919,170161630427217908075752695060433868361,89998927832279152756364975651682292759054747027951367762679378,1372146788937464210956123212732578598000218,93547479541407729577300728433592286473760905238107,904041075565377921906117698301859367216473538402981468,22123727756501697594951418779331815109327984225,167500091311250207468509961512334661219,36997412994933269703073627549963876,163707363415893943764100342857590378020980091426408,186112365584253710207769802377219282539,2052698229119941693149811286293139039557228,6866406226038063357202779208426912894925836621779205985902,43161977915334437496500294198072943,12489789430711962799656231173082454156812490352,766340952403239365885262290209364019069825285980821105,34401264547526212615892416237639283,20446451717255293473909913005102708,108163253709872122476632163653090489304813134190197,108163253709872121097180694791625973284947055875703,329669233399488597660252964229349906040,1484768762577240275642494071526380411887058966063519353,5796875657428084449431003784232917347067852031196326236435770304403067,289791500822561956476607513468725761660,6147282553865291027858608147151914565953132852708410998739276979377791,285803573664171828623017455461854549632,737272420853082471755437874811223086321358384802514866785138153091,40290121075548305331846,350923493178663382704348382329758357128,3479275619725654016804185228305548730739824265,5782635116757096078,1742442458415276322546730273846432054679195,304676168137035910117037725,69127888258815198368348548475975210655,1312285674574708275010023908698055142741665,167497332071614554076065851949775328933,7493747365420475328704604317580319835308529319,34401264525765105032823350836500138,20446659697231835538518614219429547,116933333969616435631798770112363363417966483084972,169497016597655071893666098224668513966,46824844551710508048489259105912387789431898059434545869316443514297259696,11240555694307555319354519675811139366624171698,2700651025758472939902402098495965078394547,304683694895006758135666357,281816781587845704559879936404241192630,167497332031990796099714466293111101111,304683694895006758133307064,119217714451301159394577792467943097951820280253662733814797577271425336943218249685197197012585027258,44175248058517481658447469789109031939851358013834103840603292847311427268,40891873363218994148061853771273933,1388519558588964785868986280188419819050703,5392404042364013760587583887617931036706936521964152228000059598837459,36348613619248819002176310619412181,110356576607101797108096329737615150454717026866903,92083792115220801366359102230039012888864771413720,15745268107467110829151690978215162738039166685,2015940301784049119184123403658766217276981166002474859954731551431062131679794957,1922029798274556145704432085737845725173540,419654286575310965191234004975430807620400919882380370270782494516,1393966071924682437333595555904332160767798,20447006362752287652493206621427514,353584464723875827563219733036420634428,886073373097388156661730417064471518078129392715044802,304677643065913888987977670,11374752229942325477156662083722767599458850763,28162522416821170983177938784107338059252370406614533422451404782386124748,290170532924128617082427341,3397321911652576077063301218240560742963582052244703228739277941741532,5796875657428084449430638319462654316847371365659859237245461354256352,1039013687472172826061418790558112220505386885795583780142001281952884588087061941395061315583]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 10475013692704805949882107503409297450934864629205437990670643925986359015535142673376599104388558431715958978917405808605020459310245957877532093487154994108569386027876074975875920955168523882077108627149457828379844711630488035645596781063874203243608223836541210963629155538831538774892130320765768187072783587773786695983023780687540542044708750459213842582574383417258842299138401537000913231276648375759987278630351515682474148378922982528952892278354548863387554847541553646051913307210479140079767685369736922274910422085985750455290541859523231244502474195148653219194720802602946279770902782932638121089114090526201213900050889446842663779452250965964480795504589161623243141816661666809828957312227061897356194581805511921250093318498411995232938501078923468773440116919278960375557920352916510062853648825571389189243586160435411158859900324999623651043506720074562236736576569403864064452129583390397032486440430964115194859813213259492771268974402106008075473365895368119080949871498574207362126166738029748446874238200450649163714104650918026691041565702749477593889320435685875134664460725038800870935751077508231543997716119272404267346537317395806726888772846703002073173228954821989924224141632279005847656009993498503667101032429233599099655647912327976254565946910603496600866118106953991854501362277404172189037875935474371666848493637818720842056729610945068690995314271274764011394892097322932987694301867284838807174912815621011946432568625782046461846429532206614269678305175527487634737562180584076791000811454803386936745058433079870270977075629792755619507552540474229826498043454983612705434068673960570294174213939911280630278542980839034897413658553548037035499612205120264073025782550974201176342617909306564144416532783302147285332848522005881867280501833721339479454262715387860021714928673560868424700469230779983029893315473715846514312983644625858833717265586044558814149362435377780181813000246439641634596925360472870488286135635220320647552437631045794952190691994514422830764991479585338786117525999766005407632894027332527316029053886339561192804317634961156407525848255124136186012659040379794693513457516900000396195604495156752851548629582643978339513743192818123932154442833515782199343334509472184434632205398559549206393774023116735005006130209437686238541899621823582461615487993241950316039673361447028996465614543242483650621357479372438443769847555168871537152223555393665770444715862277950708943912414067385901267086106420501482554430465289736003281211287757118851793085867134091626552061999406444090067597431151496144772547066681832265947397621092514537238854710694674033104887945173764783460487929353844894333402974350569751350371641829185403801898100643947377283450631331325997235783115152405866580566980489287762857314478430127706768106363392071885036215901731751078699799672148606411962773455814169961594209836441817218510936763356865443165522458689309985037946567709547755019576498618238368836421654520398048146266465107711906087883243241101216487637924608099832654716127751477871842538215106626515567702623505437570097012523639866932362202268432045651842960210262316486290150160709314944499410642232357745320390137653384787415069246127140615834052678143420307952522822)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [212690515951475500046591039888205813872,2700650360901086101971891670329230881069169,12177252340817508617384373940791677836912236881,4549711394572603867728902718473438359848065362,1922029798274793802386681027614155338783059,2371689784506342550724359976441398273591317936281199931085069184932535477184076126,1889954886767403267597687217644945256111003660943324399887491598484364011786836319,126832725662308651228817182288724653354655782847570341441542951638564830746974816393337184,1388519559319190929752298026534458257447265,169497016518455926550785750718354954594,20690553733120032708902090749385063,304677643065913888987978089,5715923407191224127012849011952195775077135993583318587563041615649130,13247584645229734153758707199827817894684760437,126832725484452002712816672863371015221900595985169372971247317963306426558320488659130838,167501876123734444870744081448919505368,92083167579989791896280010764055662999913495796187,167497332031996843532411393868174727648,8511600132248131132920191109784463343631488113800031151463763689034706788120719589454830903597544,1857903643142639519630816794023314306231516170536980301439602345996541432885313775060699159035,500318200070277229429056273856919238441732263513118961665736181479325357971967]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 878961100905920717239312023379545306382830993661023221783632649693200770607359275585308941392920451644422089768125437834932125471585969161914104626891224497727130808634159314581369229877269208948446326151253261779221728226210312485793200949286177936919257591497770925432928262603595123405915684083970007087193799692811867356336435920920192034245423076485325308096980543788168436477793615646921533229784669080275307055111886290477937291923625082621908186491808012410945128699589761393491626377552675008545236123469035717740762637450397397551060666274604503085389754648337291840220091222010866310368867338825097164940232877130679795933333009763177154514403192734284402992938142628023420683618768893809493259379767079619264624741138568262358265684731335760265930547428319486527163900839141622556618027825399963527615184480525821868895942020971335388647760123814233362209838948366418337213677115477830201195788677604346802596894905172679585210832890521676903046129937546647570007261925015820078507810436268717277276676758177566860529489051995586492762122537095948115935598048904814142221679044451951529490341532438068370229904813188160129912538750071511942297876997179022583271521519534436962593313927697431418040259186418873259457742653624464837778554630700418482774413491324009837910269888162807682248237989346230110555389092451243275040236838024484061210598035122884207919375386285339258874179397080817321412872213296956987504979502880924973833089297627442362748766731876671122896594546315967419107407165618590014799877539103393199825130688226566523002652295063914628533185704579889975455924889828746173911518641408330991075773229241073850290299279803126212663295721405754819852950986695773902102086435812038682163081559234682513633044599462507052018398637668803411099234980872622427014774258713121004896358519783744823379096983862699972002517282600275986212414464678027968617568662143609473289526454479701125459311934337258899986136238131775156158201695765322281828315361262266019925767935815747544273841691822175325380568033950615410403772622352336105159237760802850027224690902105746366703709455984640433798716220867655728594167672439670592668985828271608593828135349554444175492664286926919320633076988016406921960008128094115376950380672648751026501713180397185564646143990940608198958968195746891023082346855129434231995499508989918403358818663087902633930079260716155065987290256583693997384165497526305792081223793939864940588940776445358685556619771798708636797964467459818813734795319715682853950054146151007869214342825800886337456477756214165277086650385022797425544422549784523070566232508663800604319905028127014068256574866720702544822421083374089386194690278890884629534152898876800637356975351954652352062974653019594674142405210537389879618268292927838700143791370605595969376754512015195275930994862512889557226515627236927573120041560358093092101715918941868988579904491463655740939822)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [5476950207681667727348360911425,4496472679249391230081975818818,40242836246231619833434049112185412,25963197755236404044468907309570629,2700651025515084024650021629143538595142214,2700650360901086132192085177240008454969927,2700648366166577270351923937438554491591241,3288099322646693184499247094347,28559851265248772581945684219927116,24015571384941308276095706829724237,34888131550802225155689387042216526,34401264547526065005911029542263375,92084728811869970424893821847490753507712086973008,25962752089563983933305315077921361,1524632498866206397650156259844530878257748,10794834846150292915297037800674564365531322966,4549891071638355204385110300131858758770989656,110356576607101797107680383093341082296983585299035,4549891071638355204385111628441567045143861857,85508105368150102447628187303475393256964313160290,658262492098174715913049426512554763851335018931640860804071070307,1776482380200939765491750724135980264326895140913653101702664327726749805622276845809436334692,763346700432852679515634320387932396275458106556947125,1039013688625654723753995051218694516252504667431147004754120285872554329142795610742142900927,19180029382984576458630490180784390855607098051,1053711998972518976410355629988896545453680922989042373,204715715834671364975213941032007899846,4421602403564946643394613509163346396650352665483734410188406399277769,26611719850481367213785215750380234,1053718575729995875105113833959558941624897860394654412,36663613475681846271812945831373013539505639246025000904132392460279192270,167499928180405556846685500115184261843,206045106109543777910245944523941419733,20446481443539504272839624808143574,341258444614200913996833975057638725687079334980983511,30181453675467800454776167274781405,13202983139547930169739525317718920118013106920,170161874014185425327182174070356450025,12163153798247295871689690939512721381382106009034355546863,20446570511142031293219598322637553,414692058633081583300173769026808762312649302728918620065805474553,30505942510100884899464909291297530,22068044119972070678404813124016893,35374384431847737260811980162898686,2206991148294064934119577072054931702316723766446950292223,1484762178059196623938228891740864288086428216508783360,11374752229944840654428025667116233665463884546,6147282555874405013741152022971583561836132006836497552420243265952518,976597614131741025079726408430225816450458943449641507029451656697273670275777088060526375791738639489806,32291636445128713828308099138689807,1372185340687458679909501791967379961813779,6179716502973148128996944130289533824690419005526610287382,5308436808983341904229223504663,11374752229944840654428026110720823367454563096,20446451717255293780216265686162203,50624335767863306734774185807247300947433340549907778145360669,169497016518438998637760115690400586527,11240626497634568178612268199372124445558971169,20892646864586795759316194190902671780450075600534528195664677,877104551327997317468215596548612184485733650459322886075220859686,92083792115232100210011083796616990550865181809448,11240795298959860601965833549194421863846910761,24015393153007870083274670648597291,30923220837043389207888167699058742677631005142732888681345155329647811375,22068687872975442687037827812203314,28559851265248772635991076624145204,262605369087677244387820257154517912326407585940150733030452332917324366726480276876499771,1108274403851622742297680205832207701979035499658292900691229475939195901850253287790888459072,285804709201811064316636008327815830337,167499441600669652384740437931504212814,26611551471291883068604057329113935,21905626349338176376777806958402385,1252389994361083297980709390106840874982227,186112365584253710503224002913869241173,58751844202466653217200540179319004651088504498557239321630832916679433049,264601704430422185341669738842721093237459351382680882737011860034844299245518393471966051,1676351158447707014733127633763733895507530537201900389,546329209269126762632302446688593689638892361587204096438724303721,2373971976685538868198003291453093691431786,3169243775968500065764688534380,289791906777763158809924318839562705776,121319087369427323371008308165183199401885728611186,3307908780684068553995091123059,36348613611995264138558119378983797,96250113349978907374726259655064964707342706262207513180410312058495788396068298861461901641427032953,3169243775968500050368572726140,10160583959959087443368128678880018529743009270915102437458343067499207551,419654286820492299740726266715440730766243562037596957870894455680,34014232583080550222812712390285434417471441739973202957039753156702083970,9880080916568176546463775808931313968576584644728793245200349844395486179095996238000952644311943,24015403004543045903271312713063304,196734181383506071096749467152341539721,5716166955926464484867832527747743470784345947147515543238093658659726,269853729645560693939083352834664274831,1382948127951373643553947296583581988535430464559848337,285804709439495551859429021114890132371,22068687851214777970012095779478421,16771946276237039124156189548710120531133373337,5904754941027072991804510643343238979924220068175807133103403036842906,3246173358413986386252178268107887828141962432520666156611856427352075418305043358,4991683760158820860556136324000,4549891071639085450359005602841166739734109089,40891873370475058327414990164368290,4437086614293820216304707607461,12162650953264097235631280800771029195700680738219020950440,167499441897799447266140200160864017321,6253336155330020725697034381665012506965641248728045624268,6686514402121220789578522379302507591471580008181920248571321133571040,315254382410357674831969879799525625857748032594238987412065366917455623944846028199131492531367036685949829407415295]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 8563287957514505162171019753382376968128589560715765450901043241003266630768399620512149161000364782682575685710088593395007367334990972460175718022605935095745169564645382677620298656337044633113191835860136160624994896748396251128774333637939425846342649244034535075465675026404463999848874480732087453373699422295445234469757767756077812695834343668851725709995388951165799640246477351957848912904254464589893177461894452551894063972125369116962592574641689399296389314943034132760976716487054525079586180055843939276073421595433303631608754847180779657182523548805362769407646473535195725224740616591476906459489268102640216710861550934529831031375411976171648080492138173748067455661155709810437555215645818947120070616954284537406543591217642054936550437380800116121750236705440249450780029762210384871477735106329643262196258851046792092891412960341846353069753144941653043486292760225629237933581490603342242244059092982366523519707540817656028965860160443827298779363462937099048787475696143343953705752752198349009594687183195134792236565159660295059146511515113142656604963105969557115249054391941166397577358045542192896970691258411733969018685373123227853731992697400086084750266854197747633402342669314273856032531676212993034340761194194944263522794576277707191078114559224952248361289533715754370511843898268223237779686720360408043658205238340903245105408878653309116638057686282395467047006165843397394817068322704254990230975705436695719553676921327571413923432069952943126323605764368931843666049435356720075732033175494284390981663724344481698369174660279376215071244955055034995059963498260124406616134658967711424577055092171168633318881850288307864099631813732193322678254181065730555193378416424706318672772756914818554069285010672887226820510851343576358692702382122086354917932526839028998818138165443454334117424080159648373270082932590575094084152622365943249421268260106094343041548425653016967902689226765933568198996198732768393949334291516962289607375882832714787614582630807378319318235420017292711509792468156719374612415931531302930796489261712073301211559973417547522498636533281272240633158496378939749622204321333042433583885859728486334428222855357460630496440358466957526305267690340157152216590821491664598528534491839956673586098789926546476289606639437818639342029410225522558200417334057021890562704879610690885151440477860790329496163399389152066277818268168314767625693717519789169690094845311459928832673312158096306521096021069112056071550068632563041973742687716364713959465036133640907536701692206451957041133162764655255788931406314974821109925474817958871288878267724961723885814155637740589960230869659206945959674280866096825654947105905679041105539876629473577943959469370725743892867823188626119298706610841149253878506375686869567057759523275355318227761162598143854692908635175798446181072554615172530384137198572770083356312517566474249264894826615535630947647052938208026566903250055941125080406686154084779014011681546585201220243118035785835408597584421838323684874201707264511267207997697610583578571047604837892673076653285235904284139451294044909858728566364450177467722267217140621298936345208402526079285738659637215396917315548888450781551671501350971438040225268747726293353191121274482461517210760647801995193737552428299019811358895227977682010170972431129406094291002592046)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1043089252608904378815311479216177490944358960674091797352687374476695485762139662662391405574,3451292827681857192715795007677673874703742851093662851343179437349905,6277856100426214447660222532252480425874326004571593514011,12489789430711962898691435791652402044701252637,763346698291915808240063410836686163045946187195882531,3248520298910074185852009978916,1388519559319478199541554073727180746529830,1388519559319478199541258133177468636830759,20447055838044407076484926832909354,737271215576013437888336702024194085085946406544580937151900195883,754361386225561856300681137961711303846943175109581878,167501876113827300435873758537426934844,1481076360281524862644991031980984881421374,13471022277275381694905408898638493670328278079,64284780483442624325179913507825259669559732823545593446505543,1388519559319052290140781153099302191930444,51227329928159833696436318125612537851892548903273580111240274,11374752229944921635489456453188479085824089178,12163225700840544527145403180251292755143472531987590716508,1484762178014578799987068830977179318534210281346079841,1524632498866206397653403066996072831523939,196746189847638649423342613835099184228,2439313503105884573268244596060278962461797,40891863459700008336868530705833068,3437807916227451113732749952948930948888374264404247853081015845133431,19447621993138584285662053241047196858574314618,169497016122274003417164726731169733760,1372139477291110859945499496803646630272131,93181970267691518723021482315336392953191554522248,3397363055695144052573534567750340614766428230080737830848697710255281,167502281781742983899423580904552144055,6253336172871296674543928313976876148504464791046991125710,11240517564073024606643551822253991222338395458,230707383679058699351522634411502201138380012880728929779150267798851543997811,1372184008619549178019807972448682385907063,51227329904211302491722793565224698789561534487046928124353938,763346698648684154001963819981643935744089606842490267,28162522461252807481042203298790950298269589445666971923418431895259356652,1372152105687316785703973755092630518930931,1388519556073688476887064081755336770756086,175077207921103835186090275866922337545906066068580404740928092130441206816899430864756223]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 116394577180661082464885600710009241202880734603185812824402727215426228109497461299506231738986747635420004694710815838875877703938146278462436265286961844408192868413415657775795791942044145888258437181372360844032088746292419683567967320096593641432234398157639681891368766910228268518358407161681849411256096538111579549266962181774069111181976165415727041957699370345726900851474022089793522084033624135350065733614145556583882500157062439923473940884056640038883055836038893378298785548789470445626903417012452913939969249337941993027054323748203763455185820468197051009118358350889303960701948485084157942869755944033995565286583861468423352470041772663036663776836881748675239247749035107481689654941294766077132247392237723724636350260717447739508822232838156155024971225369171941249892492636288954567320064217883597288237539335912655140874711509636560648319397726943182539475540548765342916898812508740445642435104931163660325592353583014187704559727082083772539211650538112627151705274686904421548544079082213180813712636106783767798123107784135394938438153966407763442765378821439766661996790793065656625082933153006419945660280768418649798123394523694899280026860913026217934860805075816217766334804010029500225724009547600065457403291312281950629978253404378784815561890154831433739016212067762749575190238821061022497527371712162607853049677699273093543152442174124814746332903867826349762793918187428413569988226559971515950395688859357249956512223321973665083750620375831737781973404906878397034998868617730215774019006336301527151162008407006930451904729794073078256140410802031422450494099420906693047236306960472414510976012641328366750139464960962841914386663839754757193055193554767511242079515825241618260746386991830340151860039134128062974868204443849021421580973608505374900083259761833179096254967363717007382063913185322550643510782384429920496353171323803277056804204981740719263115975067084886502471226856651271718769300448436852676375722766910867283987902679660225799432174433660339411022314799534521603995340938741391901566930767490324123957174520493450005084004633658187750081959317733581400847849967671221089808294181735693877815786244395801361878091276375520852173120755966722112395284163137922312141689902579216647751869589337545841670544037228127984768164586684303643805206727660143339858511677044768723529829566092875358956090602294396687646416098601176991877305875671630477260142429252896545040979962133311577931445691244448893340413483152074241348028778205163080418065893158852634803149736980784153218338473526003493130200746311953257836519657306117493336095261717748417928006907798078352965208098431532473260181039228507600676857906986531670452891782969651731102978319594161537979596401375469847618977203584064398559640456535549391432560876429398246317323781760762040336372519059879384339554514315091377489640836072353676765154658977313347076272)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [230707384002582998884697729417483146139129607879154401968813662303819814510421,230707384002582998884011108551239613791240512878203473549027631113584253181949,829390545974773082776955908245267541184243083675034742414089920511]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 138260370108348386209012791519506247726686785210926252661512567067414611497200596437298934961361905879460163690672555366929204848603732049690354720858582519943072009078200541383804372180682021875052611772817990248605422001868876503659961345566682962503567120040450266385710665642213227222221853520600029109798128841298229496304514828858832538897260037697687297031901974960521773085837463200852610987700221888521224691285773281142162002087368014178920954450667273662459170959755754135799709843276006068720480006033230755228404879465271066600636678286019951894161323121799789307815873435011790260381127563751399767509332445084640214508697921435615337426941013116614683461317659687122112217276754006310204439681190701093279476933709651384455225578012056705300769278759936386981682407778392387409534365701193127616384768708869940812323050454518303691850436767076147453148533541375035511839251583263938683627572144989163539011800157584467376522462176618234480477542449859134398613870978308521810129278907455121204009380379860982136047966983849737056139169044387507221463660773495762815488446453197834651527271561764887749889553547635041124400744980518368984214087999862214736200313436561588272656326602699050362620986870677317750344273246848232983706415058830031894909705911934934895533430383464827478810705719244871029703093964098564800195264251236394564428916294914077523450247548464759264706760035405723482201357539345437790666993021253164897081608146911839923708723965611113811980102873763858986641169924034970092285847788142872534752722575568881508122129348130585062688989294106454837681173635780072024618635355397711533686149921011821422094232846723062280104297897064605937130187444669497856250332357161360812753680420304241250640379007151707363473996878645130719597989268319578298879579286946281287368488896685593249047625886998250088355077303454618235195181079605489464239895917984137287860339158618093280863389022679949462294233116377314674601866458711075657367339563899190299472789425370110088641568303637657150910936793462072651767979218997678859534274798927626094226206106839224360936730112529265910235874829926176175333043852182241437694442194610730401411165202214753434118797615158884438953388345609349834732565433391374977422416715581511815043031841627879189868125559858006973439306599022358912024444884972313928286521638705903343867216371507230220981301305795606546393383672751945719199559357786932762655497070651856047672993613544448868609376746018183673640331765795787914993860515894048679839026876890650185099820508564371324014077537160545183850107374183681805836475013623277220968558114289002498232123151447525890822129890114634170566705435711178979566409882096094193605114651232965034256098083210140)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [414692058363332428514558398475891050469423910290553566337679073497,1889954889749159926857819074874399698054374577033880620923577920068039471190352349,74556815049233490063553573573150877720399293681235000127141544657560544263883747625376987232698182855881893454335]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 10821496894522894977295968470536212785905341909940297026623325073487489183577041312948409853835802408447986958594834026952122162901764887530997947818573077299013237965107181273904554665859353148158778939244872792841346282552789901005030384951719108210003641330608593944699243525217405354933073631556897408247939342562844917468710281999392294056943511777172178727954479276774890794579674478864477825189674789446762698339739147496235556973914150168800767772613787928252233648456207295006124486408154356463725271946972746104862046316585091175891401590911371765151008994336931351684849280626596646610877513805291888225328346499092457676378421833012763024070955854904738756924333034422851376369119234118853902537801466578927478394204283985506586675698164478254173780664966471673227120544133165190825662774370131604478090524045009335746514978244166860665531856464727661524696183049999749411585743750135629771374325386690855333785291185860711495738941917712782796282544028275070588830785423675620246979012911606532002346027409308518898823732241609614134171916860022288361160493830893593630532522656783477618847681519266114658152919028907257664660981328450862355899612138381522625254889935902461032285846874729223119751674190357714779617293503463099004969536918943933004076178240531975465411283946670848195205880977680292604123625017525976454475080353397546440561042321354015794672306760624306719029642485403726786747317019984649375912933899475911999400066661086102198142115690718716152507931931996204416538736661786751858423367584785412176054733866212258917109207634776914372908025399062343399203785803172437129041946190254391701262361627823497867721150400476930466228923029981101854535356928639311839952767795112592861136926545043651052307969466859850697304062867353468696128485288109245019236302501926149526980373188096466140070286477086657916761957864575484427082943637289679033297538499777358228801905135298912433368237851681920774974715741334951510150414542868837729630418786342546271635779117775710832515214785442827544987789071203392846798690416842150982948920135488478318205955137832895703741208034516636601775420411933391473974807262789959350577484137553518746361051808952996569001130159495077090768294870722696688834390145038742273639288863871453166703848190420085672900533381108147647581989135524913564421662852838601536739283775406979252749213917624575374480820210563436313497264709756898153095661371438747016154071751727153940198744104692361158979880190741328513116444314324423874970929676476946728699749102069503906891145371433349744307575274674034213410763869012659014394713842941023459087460569766062297942630005433667038856968723616475481538162616052162487044170698728116554487063144859577554361192554157)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1889954889749159926857819074874399697831361673218894972530648929169990939687625232,304683695435537670540370724,1889954889749159926857819074874399697831361673218894972530650257407621840813269961,249915310332799401539567716561695024075,25963197756447100751516811624719327,121319265775386253809068694542347492145154882806753,6459235787569070093857161299053593820469018912791823218338865632643621765171300120053646426641644733140673516,831372072820847788005666821731493248918295556081416305513415720445374568760990156033576839734406789577166469228248790580776162185680445827894443550510785535]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 147409048956988521133166528302781883996665007587290580235396282045046428912350680108832471405029021645002563560056844422680727069397547682707988954913777422150756159359881094848638856339999254788985119298877869865765164839817598041873390183261012533012693224816181300271302941266745169406198153424063727080403803710477887134783117328290385910117489965555508609150983937605724766530920556551708889565388420259067190116102409944552596251457543374004144762987323203965378836816885277900693114708773637376737215565387535026610318423633599109149025473561494669284179043210557217864770573222143385836128383691625637718100191433833331957950386540565054842414688124356056164478232558749878721575551403745799780234324658106449531257237182226434048585885249194081269020895333223177380198532176903714129579365408078798764223171841528563918083659588156059123631798784459065621876615861361533915496734754613813720589251535151783518703137621230926292138111710614381196705787903125322489551471193070902254797370625442615495689515472968728154701907468935993093579003358653498073432668467853108775833353263446022851255792896614674567877792614756375464292481073149996687913183068261427318820042416035831464198935107596674514901858668882250900826960318857105471790720575686143941301886531986868447077724399833183850299013404641939119655875235641599118725936449424141667482195954315840553077755135369178763176557722335135385819284258459889650416007078196166229835639653596301037919635483244553394091391677718217091556428122410322860168461850297960823467601549501143585439780330596233466067128581068038898339554500516972960101513133048749162575945962648851966118934989355292278374360176713308940365271367896125454384140193022031372539163317957548229281688510603170329202418012759957243330107495234677361041173776418307039302828404159067244206437517754207118415905081182498375975177496078738364179268580204356426922573413395564487505510464723417206206442748282328655435993983025204939465362876970025305544246529169766958705363798927643587154860703079093679872367641870865467065146129759409704350215143898627171725512778450972741364782803570650676043930124177262504223448437600928209166066928737249154660726877914109481252227449199804226333816466797316819481601680427878543759521470828382975911317796939926287926113242329612891460462805338411002885584744114943847252183957662085359908462465210786358724680318253211412605263150810920220263077297408391800914233516264137377811824581672396878427263324139075508129280334399233647877789385110679367783355405058669979831429915636938458402778585698628987221105031776270291912728741289847039068155569825895152398165519739031661111785056227984054388736359792232747725717879596128599100516002048903469)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [40242836246230291163457577316525277,28162522461252807480958388371384139326682115692181805604604150341464859870,6179393204922288886552984727037808376326283809913328215272,20445897010097916848299105818158316,28162522461252807480958388371384139326682115692181805604604150341464859885,1644371353084009455714980993063590313764081,218013838097109953447653581084436997362,304683694895105715255911667,11374752223960150270791098694127133301158454713,15482510456825118120863686100102977115282472483750647079024859825743210287009131242986,108162362006762503967993333191864079770207206024684,1897368297448191151856337924215815570177062258263467195034063237653845833256052223]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1267729001613226912406171748743422487875358221987184670921579356091888611472508231440159879628424138395376493927996659383223449330111534549195440710274369166206877074687916806236890506837391074218661505220311707585397488831167698578528134104038766789512666016254947243089266267114858262752058710809493477528372889111185972240949297109818394648636759128265496415475266874051612310496494575235870223419886994200165435615010062652834155017096556277671219988905901109775673271439107955926518954984895691870730322490262819697353517091220672171562646623265987961911784129445942163375599922626257947158119633190142938201164123905268906050969366480359419805284084649685720160703626281979362082189079769918438133478025906204853929985454117040623029962237792229588047869959348861012019758014331315878769106534329598003551418524106717544223335786813846710238913373406870156528505840888761594459060329154200386595562092716007138062672161653656782287608238512008372911896821356564458533226391424731432195384039932069477206230862275396630716019323655308821054432351113919061358795240694028124395202455123551184659464323773075369933737416011154804559759542616097100317580396285872406806393183539757287420752530404465962923369250907919245670537655800515637570573876380896205624603201305045756135165576318109464747185718001524690817675441870897298489159090389551869076954109687585353709207143664217319799898889560951588487942697913307563786695679538964976688438146627465859453008332273126647980138717943481941687639090725830545143353209612946909191459114588588739696458681778507293323747330326863169436223156166313679135621298501136585386200907387006892966310545883423825049776289753399025844142757487135905427312230605938370132994764033424322152035068279197746726007406065264082330859305736450969804327383028037733856161874495711658191081430884760146235499906423337638940635060929545083872612009136951072421201330905698258586259508424950013486179943056343001466245086565503999189521210579121358344212793860506292785639543725354785897315452175755562235600511143068199341164124129876994658319678859228457580247569488932133841683963779176568703225505957494520712641715415281749729902755876731889053858413664339751225456887565745231428725858533471237762442391601980191257160599905368169823672111152115366415615468805953368927553110882011367123198793974556833614795889990638344391458779397599366996510256745380400964663784592670489201549263643757200900946160680973603322777160672472743062925847801457979018756518881956942933174929674672005699247601089020485676005181786932360200023686778465842718229643461598079296845922325725145295794483317055078799993075597846410177159853027848943061024464894157049377487802501634630960952195743934131802871094145912351926462854356979417260)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1039013688625654723756976673038729203127915849011768652442309159040547609567356850826576504509,106868981665904037978727207500559821218194584559129223205299904,172635760365627615813375695982632200009171086293370763118270437967912417205226185005019988870206154877453372826252580170733037338,315254382410362154321287349185617457497634065173981570160470289955229275966799309070324013130290742770126920509138785,126832725662311367645751335860477809715487461868611162612126653462704712221865140170106723,38483200977827411416172772117445718644936609781572967835996219129644106160040897323033881844968061275355085907900,1039013688625758480708921127636849739020281757029519083061841359463891624780616084332298217435,6253336169947668717640489055467741833541020963995990403053,2700650360008570947729570576312198826993649,419654286575298987089189937355412616193845919562937090196302768123,816224902578159172525901858900073207234959767366927908604155045887]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 388299852907223327624078414640702383053399065400013712623406727709400327604391407106063995694359490897024334110077654754502469342301204551496357900897590423237190586776423298646187296340841232674375656950927137790844484775236622680092521042367475910233453203842063357895064485248583689857100670530068990796768695404479573992796136523010826087134840428872857896857627890625986181248550442378076076773712749874178108746259286152526079970425585359111581297294993850177767684927229351479623080982771061466469661808650036235833494744275994336740656706456481639239941015762934955911141198359166775202416655305622515089726447455751978656366923487221875374477164558742488564139366504241440150433602317528311412827542516963749926586088484202208791502441524005642623846743148509496103394248337708503892302802598874662277403526872896796776554157239651118406300822677987213341319174166386976379121945790716821765239966290182795826501141243930623702348486695526888111722300631882190173592963954191721194071444788114951104781948310152721626641050959739414534133304106036388857439197217577527173044585547993147317414140160618562392144188341781505944369899327473474223249367082973055965119939527811929968569168551993976494796193286290650457090069116005974264425849625700278135002140184224328485358422297260075257318830350340738310960952239992848380641655724588066537237043263236927183006354308257106169766490396575400556909296816428144598338037345883480545637336068315995978442501348211807451925423844166992726237417961363761272803104475762587841089835606077438034065438573898325916247718198054818375169916185128294004642389333336970517922496129033855542828000550074493527228070736476093229970690926650340341656360369419716731108571119068752693229153451130219701803389218301556210868071416023438189007164554327892337210932080264156351061919530767967309979093140598901711057704307997157757805487488014740701251958432635076166716045895597560645024900493348654496542984115971064209758136434299107952010126474179608426898016643005867085982928838250398077352411165673358201361468520944109317825715295749404480210288299385279324341775280907671740294471298707170050858024293024149433502270340139829585567538742844223431592968984201869659442767812784173958832911663648317959101389650270018145907699810273300914070024907399504598041843097567299786671893618354971074735933560440447194796804584787857617986718089761704421623378593141982017609029819366472716756487323707784467720294997277719182140765671588189929874114535249242293798460721148534132861182433710528350787068593131247722890807462978561176394346662420404893564311624267299342262286889866073968353681605182029894626140703909223364973688861435924100956158926311535432926810343035949484517972272713107330131457186517878028)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [51227329934146145785698791805291575944985000178100498483161100,3437807917633742653661384493524804990036419899545447362047247495112740,3451292827682102418943655892244118291683371639268160599450962684717244,230707384002606037556075893481483430184112746818767427067972065765789231655118,15482510456826112080221843250798694475904835442403530968685899103677432509603645761750,230707384002606037556075872529395957408284523523365395255899939469792439085422,15482510456826664219929592723203446547344011172325062551174664390547968957840638454237,92083212241401790983338020389642649251648827206113,1644411896403872430714625743544165386627554,11240670056436882961647633489363497219035408873,13732668690003615902810059699139143446690659744077180905964,20446768576709662863134402027989487,24015403000916268444427422236158448,2700651024622608455476213934232889858730481,69727028324124373142992028833300907482290196716038712547311423093618204929466514474515333819056368124,839282858953676481150449504283830124743098230252663382733088631294,419654286820525226643381257991471503440211782294319296678897494527]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1627444874673971329571765737397227861902612501249335644282990690372217879940788818211542551394748954956130740857063170180016076430155188004405579156585022290102463006062297370689373168808504331917578209478902083726950873097006891551307256293145803580421642510323781156329546992136631839823088533386614026511238672895266289948474620527445374245229390965414272753323920064941096004159236791931651148883287110340468773598037298340280756626958447142672617299938631912038080480024423416253791879817413775725200246503003264761523917479202323093793325758360211577801976199633961199981215109381748353704778246742340709070514219406365748647804291023123778063349810028645898389749042353408230233713872270769946281951681954451888861894203505456102923872671556502975282975708547998511776992418996955210931817665703947157838958373276952947833810022407464208774987780241458947842447891692178395725922089032886722269983927005843888651695735082715700721814783762330395696814334797918844186945461686473382376448023477657214582229881314911748979119351928474496969351451868660755053091587110319893127630563476818167649464048085639620204755998708826221448248448367147363442562435824764798511509454795230412173124870592067384982262176978226209105361068454595943973364082523655874031566540846123845713581040371833859680915193420238428121541736727130216454660793539792575190909702058651736983079518138171602940316972061371317063544854954844596667836632391986974163652236352957398621217180795848037049075019509860179968827489469380399174043904986137651397836236354115767062269292564005198185162542191028536255800687705841829908445423184849401019544585594930710452503034946976219835342424573310043779271791276984002359099665245405753030347436904021995550725835311409506772888864897332659109746350194056784326840298333272629795719740288966805347085176789865681346898523141355679250473328074592034512943556143890771035311634025889124477115321172343913226131997483442221093585354706160129459463273929976978834001425277275975128964805137758315463831791861125391500914298022099489667681930001715047946335131425668562795260827553798820860367871607980112791693527194180382031611756689617488896727469355711002416096963281190501725279950100178814148493467274157045012232839929316190588299188401963231606330925497460974021657259472286337858869976078491480512055552168522949647537295638936853983904456765610474005356513246115580516462643939859115805444897862670949038520791478792330694562008113302291995193683084620554450013494941212429461910829603584201689561724420762209101625422186946228259563166590498594695720614686976543170034253449243086700582526656810840211853839992489377139748084207869024528383385422839729138843434344044891451534532801449939781687212415627434866205334814956711729081721928817763686241299564)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [126832725662311367645751327632351906403405945864343461902770496826585059482025437088033328,1039013688625758476185460670438366503561491459253438132732616708018032031188640541897046207029,353584464723875827563219691251489122870,1889954889749348659659374111659301037155045124095014118036876366072724789282319156,230707384002582998884305410560118541565026579686240457931425193910303428029275,8544987157372266147354488281334084129204973477835513747710029164415505142938269550049720105282407,1889954889749308211511247433368622665857140570205917210126511155200502126438624116,126832725662331269743060337426737027057727630972528839291287447404608850683758548944530341,6277856086176127310884275727473127738503442832652887141301,127330231031362205509898699465631550188364666784921112410372960350406065203072530563312576,1889954889749159926863443799414969101609818458892437926604705292866712985908915183,1889954889749159926863443799397009073051808892216097055496424288148368909165243388,8511600137221667061285359191420130048323231541032864228392837905057320920891414253827598409903103]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 506216675803388792891397848282870519272753880822873287299755699642805644467819130732470025185002518380792405057293610652909457646037882797609264294721128494473152323889161506179434648106440823088866526520869249820321181184370729660946383404467716319745180285014664596567801062635212180254714767457981604443331141172061907447198713829238204413042342570179806779531701638699883188186486028195420079246283281992916209917314058519065619158217465368622745204178581159763404328971118635247101637608260341074349540267758591993482242014487671888894863726826988279301801049099595820936030248456505648598323751136416430640543544633333579147918439354918165482590878927025668080393306800797623591666705903400116676545867451373942731083825173562667955662907808081363481540757725877328463145126200667835886301017771558622190705728799801897868696932766995408097855341417117351730015995839018908844501885971409214888998052243852702304599606792388268375864125116725023148976543892556654919125185998139988983714138329000453842551858789705329997313156847419107216185317240889089733995545195879455498518985214659998652397704704597166888973687508311331746682072820293531050013534704720849336527721421134016226251665504151664628522771805814589376652191659593824736444831996473211342485019518165668367982686893015232866900304258118866206143185084279515797358136193287310114231973266069683323366928263597983151987346284713041287027005613046338287906861142504224656970396448994543255423178614406252127475060412309487351890648590504102579529347068327108572202784933657916814964122189770095261919410804109643962048614028527825878070195709450776334679119814349132693136653631954183899098464907500036457114117241071521905430642882191973668674512338468040378870162519705680152574191638559561055258048636001743212473757347276954333163514204078887199647108449002849917253493304046802776921246447723384452684892219654745018879706707636788599523476826343437202842541520215066314550561209668058667594382988302699230249792493235969831174963388262634435343329966121244377417157724896564283056560008233105281118007892073516881667941990075281532398759453448634117316079702888035101308199301972779258230222247978921059751977398317263395566580366137065545493300707869948660281421744568790051619239912348747503757955614103861931312827383281146336646341991991879078654926278105796486168797507219729307571761077778209538228997205317403596432085636530915954206476107139666524898758991055536783013371616011986589878625646029262303269252267846698990983318098951382068127461897024025085687576627812251613971208930012402906492348347867166009054198350361260351076632413911490649044269958387688861378956045715401875097154185054636588858028665303503406632480230489583371932808839152787518941960148003497789356534793)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [15482510456827547576057168488780431416767387028200645804739864347014061221651356429337,167498387371009582376651049078051319027,28162522461252807481042203298166529432710731997703971811820262584813202684,230707384002592872515207411549123563103446266348301916255705150827797164436891,1889954889749240811644578870157255797604133412553917425443010721716807950707830204,1889954889749240811644578870157255797604133412553917425443007179815805421657107923,15482510456825780728992390104328239493973060915641691549229169219746302652611700043242,1897368297448191128818671225713190012403542776157422030503913607757445343201046000,230707384002582998884305434511938258805121176110101176158211884957127495757300,1043089252608919192965176098125336275396286444871980297062875195007743533990414931440433212927]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 23327317118086026286274129844199169617130178353510044398295014646306297210280510427423122073773951273350506164310257409498312837374381896070537891271708564482103125361103614533190888361549810717257914925127749844841757923707477567093261408581542228358804369904373539586720948480696886408296292192710945799987556740480404005510389036745105891958148880359841900049911088784552838436725509357852336942176447278767971738426908187730961294644551043963854232991053813392260111080372989572455819465846862353286334817097425255377436235632694773893108718538306770013604631174499138083202239385666257254765031956051918549741228695639804885324040950989275549995572048060277390887955949173441335275758138369974017359322289854087385271259918550277842455393310858855111928285564255032335846783628247954601400998087834711015590435856955859581535943381023735673058932741783002631954225012472685451805587043534855103285894402840401267473602800009581818469491910529061876065007215726202143036058151847024829749713345568901133838606902594827439272596090799576058802250447267232460193505550246949851419368302408380985836774686474950933128760274852745477062767183593947587886982012226385985702533775071057364497768816280013452170193588364179751068310997786097951477144681926346064607777231932259854976334203099883730086026328033913654979444157242641994262924841527936262271027177624212756145362875298273668839220716685486330409676234948569500718019708623347680729576306890486951692939227967663447387709732919903409769673082365111924800431068422422511704866661445583586978523965398381597933413137686955807501385535446842852403690527964754005897200862180917268296779003983648074705917313714972447533987534142132372386269439888221188886480787841702686834335413011232074070746451886763291265295620991174982632811910916295527400501844742694300933951690822791966050315469690880827693084662958384963322501327623199401265235150945685207178644318876115001446230968876288595527484514167098399393614112069617480832465857023628635287688868603927635707187884525699034185791995485408165084184173798587955541838193283754209291195516504054445423737026762318903605960654703130567342658380422156061593984862671817381062563900614792277600664403913725701565658906998839327993014943658035370453335203139205204514974687274818341588413691521905410136825248099970429942481981302300484011870419251522207006548975472256660080683124774051220005834914115479427334551508063695358426596908856459728693279544262460126023361589568750716808161967695564826082314914549447728984463653013763284655506156845455749712588238270439146864857809002132223407372912556173407574678753398853065619120658135289083410339575642526338764148774161090079149321702403262437436453673618323650361354457747048281093766715813805515188384732981320035428550559441425649562817494061828016941)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [28162522461254012758204026075560685956539711543230972073122950590756925138,20445897034277023536402049092333283,230707384002582998884011132505252698606262482802122623212103091380940122992502,12163225700840499882092878462988918447721414659449933967227,1889954889749159926857819074874404813399308215988947121880545746052132269753216898,1484759985806680731904611863564301331308792511741734787,9101606029825899427994920705504279038886032115652712070251678437761065402896929629099010457250033700853362687]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 424700048466960158349337714314125983740288119302156346921214437607734950947118016736808859464806311228290351613843346540780085666253748646703820933152366202356378914641302563125129600144621469109253530954297916034706813277495420815227315969054574250677237579680641455970942971553423427305461380316019174421217723846958057691035806018822467681233720656401981236311653925527545449978765588131380678314265556282938147302412003109228309730465555865072611784626391563217470692359433027159719026090129688347826359441953392044506018964516042571182155884979009754620924465994687744536745224693085423996107533923317071137639259300696608278852983992169602636740087734404837723777436098115707731350975138952405928385710388633888777245748862209559307987140137233818104425044866730886981466526232315736952792943410004253009105420746101169075382917896931846804529726101509894897546639494644463088768982319779027497579532076864703048750441280873622669514853339367034389782238609744345566180060289977368050725478653520410964561911934740584083401728509009509572191995485233790718787783733698840871988023328838304077932096956296187939795666647572890139187124038233200917326490777427650472336402442313646484725869333966630680346540521746194679640319579373875755753975910582294167453274803622867445180166823544747241650626467754955980936103463088969774486516871000927534084630682960743592736101003595098004025637686658443322667206572997681215875615132633416279651188602524708100712355277756909274143862858274888349816066448755169350692821252649436241658317566935379754601641539893503552317979198743314536282567061557793218296292847736815829103243501553323467447941211665971482238061648728087849582343703331600765864764543261412797101168735454779715942793104919759477297545729114958209846628104989605782657309711161339172862404091504809092005806034870011361588558502057042774088770627230578046387240161429637901142290571421846306901854203479512942366942118317124621643917764313239430616483003606666080860832561107140692976976790119325445345457521070347924609943340722640577456384349368293329277073056938714239856218534350839833803094059669483001144569247360185827360591544676761700847438152929773806155941701002806177253433265059395512382966913836741312630876067380865501569909224356778476270404868287091997730423447781278718598926595822170149881127359176523736724828248131448277062992838858745339436621080507206796846560432944127230892609477940449359167711800867457084478807474315859267158635865009145824833131764433565477769221105754876489403076531516862189587838789704179029550864895273461603763394063286162742354156005291938205924073974288594452329842349620019825188226168522185798458636538378534017934503823351659616289852590003438199153848952497971264095181)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [3437807917633399350702928267991237250315513330839561288164560299209052,28162522461252807480994312813094306119254740045078905122065515822255813088,15482510456826664219929592723399665846259381066273012874661044408681583046128551703020,1039013688625758476185461047907242140166880915046711981362263963894377330112131667744998404607]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 9632979543623994404114714271731458560167497051136925602549714058104471124007447410376996625870096706390469522977017044553900279730021741545697651443052171728908368623499364912591368494118965540155277436692946245568962196203358842415171133604062488833219773585888867274869434231952019190007065042296633431020744586723948303388397223761813233588874498588921067605949638763511913733443170176006998696933137450539471707810329759315199411737156042289083281867315697048948792838206817309591098158310667225511300840007648793286258107099059132228952201485280755669756558554706893955214836159431053572656617928203298236343677012252000391387967839668591476515753064237441092755936736257299066159757910762227763193056023048199548985327979842701170389819137260116927971722994478766035169050901540678806172856180320395308007563629541981507594592949130867194483107022247386866994331730710659168287931766137070456355902780429540279747148068648801531944376908229278994521717977148481094950019240593984758343708689509959952163332599121595711955278437310434891943892385160017060968000046437194338065281778031436548200568954530784679115159345956261157095549397890441591732377488006300081960739084981444699512227838992619483340758891190684537771003764908466176355728535711587048868687452496761427740208112757216311976680822146777833772579469237975371110632628846251074030483617125019759465558704094300340800462321593490011111334519263084220182265484641178350223996347520884729548137003907918881534915558727856684402676895067326242149385057335962572612280120779956113906584011805842808316342786025088950608812270184390052523748580694555374325394769737584442322591866712578833596798935955770178651252386415488859178270324189541233129321307411647639096599416102759325187842942186434532665830257899141509694645151332558862030374581154368882404085398880794610293766364199425749847495723084592578956372117853053505057324484578823907566098289935199552246954480932676133674184377950233396598434484919389145467150040900034852041631527560660835375889634953386251884721865350324474715548046019931900961892499767078192389874233061547447186897897241386854683864871761301175576698737266884736138816245439699500429643018253076490299865972806242407379509012524330914219340396862801083057316694542857102733300233784119902221039575526923786074519102536977223799031806751780975095881665671101014053666453217354710897742138702267700815429338525728430556964370950497710748884985778654172932632080017978656079951923806996269287025548405097347632135467895609504008520491478890487005907072222843548272967578501339347581201099476130879568627509822101472696054727539876612786217243771092007452374801158540627822738871096715594492376859117482875965556825783533474843231340436784837366462222613320)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [419654286820483319177603548338772942523391778650608698320400528293]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 422 s17 12800 (Replay.Compact.unpack 422 12800 16640302428368617103332964579263562407638633468905691232881112255476964969381965036831629648126757242607947930581501164163020811546329647802316041220319698030172921727226778819342521604989201857856948575799287467794505396537833374343406582723196948414890612867590465205775360933990580341661654208943793664188329854629994778944190620381197481163186907882902104856741704292107853877926284125016336799928333465265036313176112186257076431221882505334962248816972876137394393644330301329037682123941461918816850887606599075922101526549485928338091191019274319936285848913438025385680855757758804280696537596529082898863412080284007177883669352531126408717546152102098094212507973248550665064611959465877816982098965382306118335050002176258584477633875941157668525137742467517006991543555119243051853719188451144552243588012554268730823752319806551174921822012049268716507830751892840089993063022171987038937402885001178557305077420977359184926096728685476004430845701813729374003261673560129804091565614215100600810178399778331819695785776226335413384427194822047691785322682083146206325028880213165467807550915879476028609045376901326615783854208463555625978787878539399100327901036072444607367983714274470463610662348895098100220224596291808061369354994118777227618643738412562449339633785317237267500808800557049744064677001439374681149158513595415850812383164539675336761492939239835991354775675510823188392978232644358805463388125058817550015878337991058218811710112049808130629215717366518181863352675997736330629868020538212418299756267223141765923592470781603253273620423640129336716567219801502674272933283564010872493541385662654627943095132725724725345790397903130631408014203942661509664505720410012795010984743517568345749373777007888707979785620063884547066854118324337180364286910371453990716463480025316934235871471476616388778096616603977025491844113695449909188491257174029313446525304860711299897949194052171789692622228357210170821025740034534083068611817386862079309400875421069023277338513961753535082823942487479429703864083973101587281207706849204751838877494503720689464630759375406321451900473976881592751255151365739480561433723034137672433315017593598130814753534231822843409566287329463780824568060585786997205465481710820780558332658797419316421698055098331628726307703178922059241349224276738255020363469)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 68751553227296011037101042473584375005504015538459662131582203176270144995336 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))) 13221
  rw [show get s18 13221 = 68751553227296011037101042473584375005504015538459662131582203176270144995336 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 68751553227296011037101042473584375005504015538459662131582203176270144995336)
    (b1 : f 1 = true)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b49 : f 49 = true)
    (b56 : f 56 = false)
    (b61 : f 61 = true)
    (b62 : f 62 = false)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b126 : f 126 = false)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 68751553227296011037101042473584375005504015538459662131582203176270144995336 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (68751553227296011037101042473584375005504015538459662131582203176270144995336 : Nat).testBit z.val → z.val=3 ∨ z.val=27 ∨ z.val=45 ∨ z.val=99 ∨ z.val=112 ∨ z.val=123 ∨ z.val=124 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=252 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b13,b22,b49,b56,b61,b62,b65,b76,b77,b86,b112,b113,b125,b126,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5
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
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b62 : total t p u 62 = false := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j2.mp (eq.mp z))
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
  have b112 : total t p u 112 = false := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b126 : total t p u 126 = false := by
    have eq : total t p u 126 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b13 b22 b49 b56 b61 b62 b65 b76 b77 b86 b112 b113 b125 b126 b127

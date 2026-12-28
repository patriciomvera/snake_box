import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^1004-1)/3)).log2 / 2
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
namespace Replay.Compact

def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)

def revLow : Nat → Nat → Nat → Nat
 | 0,_,acc => acc
 | n+1,v,acc => revLow n (v/2) (2*acc+v%2)
def heapKey (i : Nat) : Nat := 2^(i.log2) + revLow (i.log2) i 0

def runHeap : Nat → Replay.Store → Nat → Nat → Replay.Store
 | 0,s,_,_ => s
 | n+1,s,i,c =>
   let w := word i c
   let a := Replay.get s (heapKey (w%32768))
   let b := Replay.get s (heapKey ((w/32768)%32768))
   runHeap n (Replay.put 15 s (heapKey i) (Replay.combine a b)) (i+1) (tailCode c)

theorem runHeap_sound {f : Nat → Bool} (n : Nat) {s : Replay.Store} (h : Replay.Good f s) (i c : Nat) :
    Replay.Good f (runHeap n s i c) := by
  induction n generalizing s i c with
  | zero => exact h
  | succ n ih => exact ih (Replay.insert 15 h (heapKey i) (Replay.sound (h _) (h _))) _ _

def run (s : Replay.Store) (i c n k : Nat) : Nat := Replay.get (runHeap n s i c) (heapKey k)
theorem run_sound (f : Nat → Bool) (s : Replay.Store) (i c n k : Nat) (h : Replay.Claims f s) :
    Replay.Sat f (run s i c n k) :=
  (runHeap_sound n (Replay.init h) i c) (heapKey k)
end Replay.Compact

namespace ReplayFast

private theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMaskSmall (n : Nat) : Nat := (4 ^ n - 1) / 3

private theorem evenMaskSmall_succ (n : Nat) : evenMaskSmall (n + 1) = 1 + 4 * evenMaskSmall n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMaskSmall
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

private theorem evenMaskSmall_even (n : Nat) : ∀ k, (evenMaskSmall n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMaskSmall] at hk
  | succ n ih =>
    intro k hk
    rw [evenMaskSmall_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMaskSmall n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMaskSmall n) / 2 = 2 * evenMaskSmall n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMaskSmall n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMaskSmall n) / 2 / 2 = evenMaskSmall n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def evenMask : Nat → Nat
  | 0 => 0
  | n + 1 => evenMaskSmall 64 ||| (evenMask n <<< 128)

private theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at hk
    rcases hk with h1 | h2
    · exact evenMaskSmall_even 64 k h1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have := ih (k - 128) h2.2
      omega

private theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Replay.Sat f x) : Replay.Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Replay.Sat f x) (b : Replay.Sat f y) :
    Replay.Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact Replay.correct a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact Replay.correct b a (j / 2)
    · exact or_sound a

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Replay.Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Replay.Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def fromStore2 : Replay.Store → Store4
  | .tip v => .tip v
  | .fork (.tip v) (.tip w) => .node (.tip v) (.tip w) (.tip v) (.tip w)
  | .fork (.tip v) (.fork b d) => .node (.tip v) (fromStore2 b) (.tip v) (fromStore2 d)
  | .fork (.fork a c) (.tip w) => .node (fromStore2 a) (.tip w) (fromStore2 c) (.tip w)
  | .fork (.fork a c) (.fork b d) => .node (fromStore2 a) (fromStore2 b) (fromStore2 c) (fromStore2 d)

theorem get4_fromStore2 (s : Replay.Store) : ∀ i, get4 (fromStore2 s) i = Replay.get s i := by
  match s with
  | .tip v => intro i; rfl
  | .fork (.tip v) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.tip v) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have ihb := get4_fromStore2 b (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]
  | .fork (.fork a c) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.fork a c) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihb := get4_fromStore2 b (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]

theorem good4_fromStore2 {f : Nat → Bool} {s : Replay.Store} (h : Replay.Good f s) :
    Good4 f (fromStore2 s) := fun i => by rw [get4_fromStore2]; exact h i

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  stepTok depth mask st (w >>> 17)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Replay.Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Replay.Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 131071)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 17) &&& 131071)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 17) >>> 17) &&& 131071)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 17) >>> 17) >>> 17)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Replay.Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Replay.Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- Existing packedGroup decoder, adjusted from 60-bit words to 68-bit words, no change to Prog.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 295147905179352825855
    .w4 (x &&& mask) ((x >>> 68) &&& mask)
      ((x >>> 136) &&& mask) (x >>> 204)
  | d + 1, x =>
    let n := 272 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast


namespace CertH5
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
end CertH5
namespace Q7.OrbitH5
open Wedge
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 12 z).toNat + (adjacent 48 z).toNat + (adjacent 60 z).toNat
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def allowance : Nat := 1

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 12) +
      (l.filter w.contains).countP (adjacent 48) +
      (l.filter w.contains).countP (adjacent 60) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 12 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      rcases Bool.eq_false_or_eq_true (adjacent 60 z) with e|e <;>

      simp only [a,b,c,e,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 5 w d)
    (sub : [0, 12, 48, 60] ⊆ d) (b : Bool) : PoolCut w b := by
  have nine : missing w (columns true) ≤ 9 := by
    have a := (h.capacity.2 true).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns
    rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 5 = 9 by decide] using a
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 17 := by decide +kernel
  have bound (x : Nat) (hx : x ∈ [0, 12, 48, 60]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 0 (by decide)
  have h1 := bound 12 (by decide)
  have h2 := bound 48 (by decide)
  have h3 := bound 60 (by decide)

  unfold PoolCut
  omega
end Q7.OrbitH5

namespace CertH5
open Wedge Q7.OrbitH5
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 12, 31, 48, 60]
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

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (f (endpoint x s) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x s i, x < 64 → s < 2 → i < 6 → f (endpoint x s) = true → f (digit x s i) = true
  conflict : ∀ k, k < 12 → f (257+2*k) = true → f (258+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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

namespace Model
variable {f : Assignment} (m : Model f)
include m
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| pos (endpoint x s) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with b|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
theorem bitC (x s i : Nat) (h : x < 64 ∧ s < 2 ∧ i < 6) : Valid f (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : f (endpoint x s)
  · exact right (posOk (m.bit x s i h.1 h.2.1 h.2.2 a))
  exact left (negOk a)
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : f (257+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end CertH5
open Wedge
namespace Q7.OrbitH5
open Wedge CertH5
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
structure Physical (t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Wedge.Sheet p 5 t ports
  ne : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {t : List Nat}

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
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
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
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))

  have a : i.val+1=j.val ∨ j.val+1=i.val := (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩)
  apply (h.sh.ports _).mpr
  rcases a with a|a
  · exact ⟨i,j,a,rfl,eq.symm,dif⟩
  · exact ⟨j,i,a,eq.symm,rfl,Ne.symm dif⟩


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 1 := by
  unfold layer; exact if_neg (Ne.symm h.ne)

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
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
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
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.OrbitH5
namespace Q7.OrbitH5
open Wedge
open Wedge CertH5
variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1000000 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 1000000 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 1000000 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 1000000 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    assign p (endpoint x s) = true ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ((atEnd bx bs).mpr (by rw [←li]; simpa [layer,endCol] using ci))
  by_cases hi : i = 51
  · subst i
    exact Or.inl ((atEnd bx bs).mpr (by rw [←li,h.endLayer]; simpa [endCol] using ci))
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := Wedge.close h.ord eq
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.OrbitH5
namespace Q7.OrbitH5
open Wedge
open Wedge CertH5
variable {p : Path} {t : List Nat}

set_option maxHeartbeats 1000000 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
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
          unfold CertH5.near at edge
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

set_option maxHeartbeats 1000000 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad t x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 1000000 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut t b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : t.contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly t x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad t) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.OrbitH5

namespace CertH5.Sinz
open Wedge Q7.OrbitH5 CertH5
def badCols : List Nat := [3, 5, 6, 9, 10, 17, 18, 20, 24, 33, 34, 36, 39, 40, 43, 45, 46, 51, 53, 54, 57, 58]
def kCap : Nat := 5
def holeVar (i : Nat) : Nat := 281 + i
def sVar (i j : Nat) : Nat := 303 + 5 * i + j
def multE1 (z : Nat) : Nat := (adjacent 31 z).toNat

theorem chargeE1 (w l : List Nat) :
    l.countP (fun z => decide (0 < multE1 z)) +
    l.countP (fun z => !w.contains z && decide (multE1 z = 0)) ≤
      missing w l + (l.filter w.contains).countP (adjacent 31) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,multE1,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 31 z) with a|a <;>
      simp only [a,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false,
        if_pos (by decide : (0 : Nat) < 1),
        if_neg (by decide : ¬ (0 : Nat) < 0),
        if_pos (by decide : (0 : Nat) = 0),
        if_neg (by decide : ¬ (1 : Nat) = 0)] <;> omega

theorem badCols_bound {p : Path} {w d} (h : Sheet p 5 w d) (hp0 : 31 ∈ d) :
    badCols.countP (fun x => !w.contains x) ≤ kCap := by
  have nine : missing w (columns false) ≤ 9 := by
    have a := (h.capacity.2 false).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns; rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 5 = 9 by decide] using a
  have paid := chargeE1 w (columns false)
  have cov : (columns false).countP (fun z => decide (0 < multE1 z)) = 6 := by decide +kernel
  have deg : ((columns false).filter w.contains).countP (adjacent 31) ≤ 2 :=
    Nat.le_trans (Wedge.subsetCount _ _ _ (by decide)) (h.degree 31 hp0)
  have sub : badCols.filter (fun x => !w.contains x) ⊆
      (columns false).filter (fun z => !w.contains z && decide (multE1 z = 0)) := by
    intro x hx
    simp only [List.mem_filter, Bool.and_eq_true] at hx ⊢
    have hm : x ∈ columns false ∧ multE1 x = 0 := by
      have : ∀ y ∈ badCols, y ∈ columns false ∧ multE1 y = 0 := by decide
      exact this x hx.1
    exact ⟨hm.1, hx.2, decide_eq_true hm.2⟩
  have nd : (badCols.filter (fun x => !w.contains x)).Nodup :=
    (show badCols.Nodup by decide).sublist List.filter_sublist
  have le1 := List.Nodup.length_le_of_subset nd sub
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter] at le1
  unfold kCap; omega

def prefCount (w : List Nat) (i : Nat) : Nat :=
  (badCols.take (i + 1)).countP (fun x => !w.contains x)

theorem prefCount_succ (w : List Nat) (i : Nat) (hi : i + 1 < badCols.length) :
    prefCount w (i + 1) = prefCount w i + (if !w.contains (badCols.getD (i + 1) 0) then 1 else 0) := by
  unfold prefCount
  rw [List.take_succ_eq_append_getElem hi, List.countP_append, List.countP_singleton]
  have hg : badCols.getD (i + 1) 0 = badCols[i + 1] := by simp [List.getD_eq_getElem?_getD, hi]
  rw [hg]

theorem prefCount_le_total (w : List Nat) (i : Nat) :
    prefCount w i ≤ badCols.countP (fun x => !w.contains x) := by
  unfold prefCount
  have hsub := (List.take_sublist (i + 1) badCols).filter (fun x => !w.contains x)
  simpa only [List.countP_eq_length_filter] using hsub.length_le

noncomputable def extAssign (p : Path) (w : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n
  else if n < 303 then !w.contains (badCols.getD (n - 281) 0)
  else decide (((n - 303) % 5) + 1 ≤ prefCount w ((n - 303) / 5))

theorem ext_hole (p : Path) (w : List Nat) (i : Nat) (hi : i < 22) :
    extAssign p w (holeVar i) = !w.contains (badCols.getD i 0) := by
  unfold extAssign holeVar; rw [if_neg (by omega), if_pos (by omega), show 281 + i - 281 = i by omega]

theorem ext_s (p : Path) (w : List Nat) (i j : Nat) (hj : j < 5) :
    extAssign p w (sVar i j) = decide (j + 1 ≤ prefCount w i) := by
  unfold extAssign sVar
  rw [if_neg (by omega), if_neg (by omega)]
  have h1 : (303 + 5 * i + j - 303) % 5 = j := by omega
  have h2 : (303 + 5 * i + j - 303) / 5 = i := by omega
  rw [h1, h2]

structure SinzModel (p : Path) (w : List Nat) : Prop where
  ph : Physical w p
  bound : badCols.countP (fun x => !w.contains x) ≤ kCap

namespace SinzModel
variable {p : Path} {w : List Nat} (sz : SinzModel p w)
include sz

set_option maxRecDepth 32768 in
theorem lift {c : Nat} (hlt : c < 2 ^ 562) (hc : Valid (assign p) c) :
    Valid (extAssign p w) c := by
  obtain ⟨k, tk, ek⟩ := hc
  have hk : k < 562 := by
    by_contra hge
    have h1 : 2 ^ 562 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : c.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt h1)
    exact Bool.noConfusion (h2.symm.trans tk)
  refine ⟨k, tk, ?_⟩
  unfold extAssign; rw [if_pos (by omega)]; exact ek

theorem holeEC (i : Nat) (hi : i < 22) :
    Valid (extAssign p w) (pos (slot (badCols.getD i 0) 0) ||| pos (slot (badCols.getD i 0) 1) ||| pos (holeVar i)) := by
  by_cases hw : w.contains (badCols.getD i 0) = true
  · have hlt : badCols.getD i 0 < 64 := by
      have : ∀ idx < 22, badCols.getD idx 0 < 64 := by decide
      exact this i hi
    have hpr : present (assign p) (badCols.getD i 0) :=
      (sz.ph.present_iff hlt).mpr (List.contains_iff_mem.mp hw)
    rcases hpr with h0 | h1
    · apply left; apply left; apply posOk; unfold extAssign slot; rw [if_pos (by omega)]; exact h0
    · apply left; apply right; apply posOk; unfold extAssign slot; rw [if_pos (by omega)]; exact h1
  · apply right; apply posOk; rw [ext_hole p w i hi]
    rcases Bool.eq_false_or_eq_true (w.contains (badCols.getD i 0)) with ht | hf
    · exact (hw ht).elim
    · simp only [hf, Bool.not_false]

theorem scInitC : Valid (extAssign p w) (neg (holeVar 0) ||| pos (sVar 0 0)) := by
  by_cases h0 : (!w.contains (badCols.getD 0 0)) = true
  · apply right; apply posOk; rw [ext_s p w 0 0 (by decide)]
    have hp : prefCount w 0 = 1 := by
      unfold prefCount
      rw [show badCols.take (0 + 1) = [badCols.getD 0 0] by decide, List.countP_singleton]
      simp only [h0, if_true]
    simp [hp]
  · apply left; apply negOk; rw [ext_hole p w 0 (by decide)]; exact h0

theorem scZeroC (j : Nat) (hj : 1 ≤ j ∧ j < 5) : Valid (extAssign p w) (neg (sVar 0 j)) := by
  apply negOk; rw [ext_s p w 0 j hj.2]
  have hp : prefCount w 0 ≤ 1 := by
    unfold prefCount
    rw [show badCols.take (0 + 1) = [badCols.getD 0 0] by decide, List.countP_singleton]
    split <;> omega
  simp; omega

theorem scStep1C (i : Nat) (hi : 1 ≤ i ∧ i < 21) :
    Valid (extAssign p w) (neg (holeVar i) ||| pos (sVar i 0)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · apply right; apply posOk; rw [ext_s p w i 0 (by decide)]
    have hs := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hs
    simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb

theorem scPropC (i j : Nat) (h : 1 ≤ i ∧ i < 21 ∧ j < 5) :
    Valid (extAssign p w) (neg (sVar (i - 1) j) ||| pos (sVar i j)) := by
  by_cases hs : j + 1 ≤ prefCount w (i - 1)
  · apply right; apply posOk; rw [ext_s p w i j h.2.2]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega] at hsucc
    simp; omega
  · apply left; apply negOk; rw [ext_s p w (i - 1) j h.2.2]; simp [hs]

theorem scIncC (i j : Nat) (h : 1 ≤ i ∧ i < 21 ∧ 1 ≤ j ∧ j < 5) :
    Valid (extAssign p w) (neg (holeVar i) ||| neg (sVar (i - 1) (j - 1)) ||| pos (sVar i j)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · by_cases hs : j ≤ prefCount w (i - 1)
    · apply right; apply posOk; rw [ext_s p w i j h.2.2.2]
      have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
      rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
      simp; omega
    · apply left; apply right; apply negOk; rw [ext_s p w (i - 1) (j - 1) (by omega)]
      rw [show j - 1 + 1 = j by omega]; simp [hs]
  · apply left; apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb

theorem scCapC (i : Nat) (hi : 1 ≤ i ∧ i < 22) :
    Valid (extAssign p w) (neg (holeVar i) ||| neg (sVar (i - 1) 4)) := by
  by_cases hb : (!w.contains (badCols.getD i 0)) = true
  · apply right; apply negOk; rw [ext_s p w (i - 1) 4 (by decide)]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
    have hle := (prefCount_le_total w i).trans sz.bound
    unfold kCap at hle; simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb
end SinzModel
end CertH5.Sinz


namespace C5Format
theorem layer0_iff (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool) (i : Fin 52) :
    Q7.OrbitH5.layer (fun t => (s t, q t)) i = 0 ↔ (s i == s 0) = true := by
  cases hi : s i <;> cases h0 : s 0 <;> simp [Q7.OrbitH5.layer, hi, h0]
theorem layer1_iff (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool) (i : Fin 52) :
    Q7.OrbitH5.layer (fun t => (s t, q t)) i = 1 ↔ (s i == s 0) = false := by
  cases hi : s i <;> cases h0 : s 0 <;> simp [Q7.OrbitH5.layer, hi, h0]
end C5Format

namespace C5SharedInput
def rootMap (g : Nat → Nat) : Replay.Store → Replay.Store
  | .tip i => .tip (g i)
  | .fork l r => .fork (rootMap g l) (rootMap g r)

theorem rootMap_claims {f : Nat → Bool} {bank : Replay.Store}
    (h : Replay.Good f bank) (s : Replay.Store) :
    Replay.Claims f (rootMap (Replay.get bank) s) := by
  induction s with
  | tip i => exact h i
  | fork a b ha hb => exact ⟨ha, hb⟩

def unpackIndex : Nat → Nat → Replay.Store × Nat
  | 0, _ => (.tip 0, 0)
  | d+1, x =>
    if x % 2 = 0 then (.tip ((x >>> 1) &&& 32767), x >>> 16)
    else
      let a := unpackIndex d (x >>> 1)
      let b := unpackIndex d a.2
      (.fork a.1 b.1, b.2)
end C5SharedInput


namespace Packed33Bank.R0

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(48,true,true),(3,true,false),(31,false,true),(31,true,true),(7,true,true),(7,false,false),(26,true,false),(55,true,true),(37,true,true),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(48,true,false),(3,true,false),(31,false,true),(31,true,true),(7,true,true),(7,false,false),(26,true,false),(55,true,true),(37,true,true),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (48 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R0


namespace Packed33Bank.R1

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(59,true,true),(48,true,true),(3,true,false),(31,false,true),(31,true,true),(7,true,true),(7,false,false),(26,true,false),(55,true,true),(37,true,true),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(59,true,false),(48,true,true),(3,true,false),(31,false,true),(31,true,true),(7,true,true),(7,false,false),(26,true,false),(55,true,true),(37,true,true),(44,true,false),(38,true,true),(19,true,true),(19,false,false),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed33Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R1

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 11545744547843) (leaf 20341837570051)))))) (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 90718904295555)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))) (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 83022725570691))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 110511187370119) (leaf 110511187370117))) (.fork (leaf 118482109776547054372307076) (.fork (leaf 1138699) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))) (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 42334217805837)))))) (.fork (.fork (.fork (.fork (leaf 95118293049477) (leaf 112710479093893)) (.fork (leaf 112711552966797) (.fork (leaf 119691183116071077963448452) (leaf 119691183188135269272494218)))) (.fork (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))))) (.fork (.fork (.fork (leaf 43433863553039) (leaf 43433863667727)) (.fork (leaf 96217938911367) (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662)))) (.fork (.fork (leaf 120295719893927177464438922) (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840))) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551)))))) (.fork (.fork (.fork (.fork (leaf 47830836387863) (leaf 47830433718279)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 84122774184073) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1946378251) (leaf 2080595987)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 3959644171)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 1015176725534081272640691126410))) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))))) (.fork (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51131384569883) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797))) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))))) (.fork (.fork (.fork (.fork (leaf 18144022454295) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122608365592731))))) (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825)))) (.fork (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 123708011454623))) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 1335331))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 1351717)))) (.fork (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 55528894341157) (leaf 88255274414894044026257412)) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549)))) (.fork (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 1368103))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 56627600613383)))))) (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 127005875364007)) (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))))) (.fork (.fork (.fork (leaf 1400875) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 59927477723179))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 103915460059277) (.fork (leaf 130303739076749) (leaf 130304812884109)))) (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))))) (.fork (.fork (.fork (leaf 61027123585063) (leaf 61026049777679)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 131404458745999))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 129968307114531869905174670) (.fork (leaf 1450033) (leaf 62126769446959)))) (.fork (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929))) (.fork (leaf 106114751783085) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))))) (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 64325524299813) (.fork (leaf 64325524299797) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995733) (leaf 134702859460773)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 105015642841239) (.fork (leaf 135802505322675) (leaf 135802505322663))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))))) (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953542185) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 106115288703129)))))) (.fork (.fork (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 67623924883483) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592289)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921)))) (.fork (.fork (leaf 4362575905) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985)))))) (.fork (.fork (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 17248559295) (leaf 12953559217)))) (.fork (.fork (leaf 17248559293) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 46734412161093)))) (.fork (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97926681115941660810297348) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 136617030250594996665729156))) (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 47834058006599))))) (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))) (.fork (.fork (leaf 56630687948871) (.fork (leaf 98531217821732469624815622) (leaf 127008023060679))) (.fork (leaf 118210990497927) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)))))) (.fork (.fork (.fork (.fork (leaf 137221566992417901034094726) (leaf 1646665)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)))) (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 114912455614661))) (.fork (leaf 128107132035271) (.fork (leaf 114912455598217) (leaf 137825513366366805143617672))))) (.fork (.fork (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))) (.fork (.fork (leaf 59928551710733) (.fork (leaf 51132727140421) (leaf 59929625468997))) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)) (.fork (leaf 130306155323589) (.fork (leaf 114912724033677) (leaf 130306155323533)))) (.fork (.fork (leaf 130305886822541) (.fork (leaf 139035177109789777520525452) (leaf 61028197556239))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))))) (.fork (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434569)))) (.fork (.fork (leaf 62127843434513) (.fork (leaf 62127843418185) (leaf 62127843418129))) (.fork (leaf 62127843385361) (.fork (leaf 123709085556937) (leaf 140244250453817950360633488)))))) (.fork (.fork (.fork (.fork (leaf 140244250521373594172883088) (leaf 140848787191137255437123730)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327672078421)))) (.fork (.fork (leaf 64327403610181) (.fork (leaf 64327135043605) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 121510330785989))))) (.fork (.fork (.fork (leaf 134705007206611) (leaf 121510330785941)) (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65427317923927)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65426915254343) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038389123694614) (.fork (leaf 122609976631495) (leaf 135804653068499)))) (.fork (.fork (leaf 122609976631447) (.fork (leaf 135804653068487) (leaf 122609976533143))) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))))) (.fork (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 48934106603593)))) (.fork (.fork (leaf 66526426882133) (.fork (leaf 66526426882121) (leaf 66526426882073))) (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 66526426767385)))))) (.fork (.fork (.fork (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)) (.fork (leaf 123709622509769) (.fork (leaf 123709622509721) (leaf 123709622493385)))) (.fork (.fork (leaf 123709622493337) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (leaf 136904298930329) (.fork (leaf 1810525) (leaf 68725718556749))))) (.fork (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 105181121531399715726983196) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (leaf 139103322218653) (.fork (leaf 121510330736797) (leaf 139103053717661))))))) (.fork (.fork (.fork (.fork (.fork (leaf 143871470688569400049107100) (leaf 1826911)) (.fork (leaf 69825364418639) (.fork (leaf 52232641437727) (leaf 69825364418591)))) (.fork (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871))) (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 144476007398866557538517150))))) (.fork (.fork (.fork (leaf 144476007394360208863641758) (leaf 123710025212113)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))))) (.fork (.fork (.fork (.fork (leaf 7181492323) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003)))) (.fork (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 15504023779) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))))) (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 146893563953245979992965286) (leaf 66528037642343))) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227497))))) (.fork (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 136904835915977) (leaf 136904835899593)))) (.fork (.fork (leaf 147498100659037338227769512) (.fork (leaf 1925227) (leaf 67627280851043))) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637)))) (.fork (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 139104127590605))) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732))))) (.fork (.fork (.fork (leaf 148706731317236538923385004) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))) (.fork (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))) (.fork (leaf 140203773452463) (.fork (leaf 149311710749391465442230478) (leaf 149311194236051052899713198)))))) (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)))) (.fork (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (leaf 68727329169461) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641074869) (leaf 139104664461525)))) (.fork (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 151125025727869210456785076))) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 66528440279127) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 140204310323415) (leaf 140204310192311)))))) (.fork (.fork (.fork (.fork (leaf 135805189939383) (leaf 151729562424653919393988822)) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)))) (.fork (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8523833451))) (.fork (leaf 8255332459) (.fork (leaf 8255332411) (leaf 8255266875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293))) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007))) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663423)))))) (.fork (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))))) (.fork (.fork (.fork (leaf 70926621089857) (.fork (leaf 141304358772929) (leaf 141304224555201))) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4227353))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))))) (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4210987) (.fork (leaf 4243755) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995))))) (.fork (.fork (.fork (leaf 4276531) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4227389) (leaf 4243773)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4243781) (leaf 4211015))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4227413) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4342105)))) (.fork (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4227429)) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))) (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829))))) (.fork (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358523) (leaf 4243837)) (.fork (leaf 4211071) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4424073)))) (.fork (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613))) (.fork (leaf 4505997) (.fork (leaf 4407695) (leaf 4456847)))))) (.fork (.fork (.fork (.fork (leaf 4489615) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089))) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))) (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4440477) (leaf 4489629))) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4473255) (.fork (leaf 4407723) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4489645) (leaf 4506029)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))) (.fork (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4424125) (leaf 4440509)))) (.fork (.fork (leaf 4489661) (.fork (leaf 4555197) (leaf 4407743))) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285)))) (.fork (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287))) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506057) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4506065))) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4522461))) (.fork (leaf 4538845) (.fork (leaf 4407775) (leaf 4456927)))))) (.fork (.fork (.fork (.fork (leaf 4489695) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4440549))))) (.fork (.fork (.fork (leaf 4407783) (leaf 4506089)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4506093)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))) (.fork (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))))) (.fork (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 11543085067) (leaf 11677319179)))) (.fork (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 483339))) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))))) (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 13422362635) (.fork (leaf 14227767307) (leaf 14362001419)))) (.fork (.fork (leaf 1794059) (.fork (leaf 15033171979) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 942091)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 11543085075))) (.fork (leaf 11677319187) (.fork (leaf 12080021523) (leaf 12214255635))))) (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 13422362643))) (.fork (leaf 14227767315) (.fork (leaf 14362001427) (leaf 1794067)))))) (.fork (.fork (.fork (.fork (leaf 15033171987) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 942099)))) (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 10200834072))) (.fork (leaf 10939990040) (.fork (leaf 98966247473176) (leaf 100065759117336))))) (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432))) (.fork (leaf 16308699160) (.fork (leaf 11543085091) (leaf 11677319203))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 12214255651)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))) (.fork (leaf 13422362659) (.fork (leaf 14227767331) (leaf 14362001443))))) (.fork (.fork (.fork (leaf 1794083) (leaf 15033172003)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980)))))) (.fork (.fork (.fork (.fork (leaf 11543273516) (leaf 109962706092076)) (.fork (leaf 116559775957036) (.fork (leaf 117659287601196) (leaf 123156845821996)))) (.fork (.fork (leaf 11543601196) (.fork (leaf 11543666732) (leaf 98967723868206))) (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 116559910174766))) (.fork (leaf 117659421818926) (.fork (leaf 123156980039726) (leaf 11677818926)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12080144436))) (.fork (leaf 109963242962996) (.fork (leaf 116560312827956) (leaf 117659824472116)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123157382692916) (leaf 12080472116)) (.fork (leaf 12080537652) (.fork (leaf 12214296630) (leaf 12214362166)))) (.fork (.fork (leaf 109963377180726) (.fork (leaf 116560447045686) (leaf 117659958689846))) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 12214755382))))) (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))) (.fork (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 14362001467))) (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 876603)))))) (.fork (.fork (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 14227767363) (.fork (leaf 14362001475) (leaf 15033172035))))) (.fork (.fork (.fork (leaf 876611) (leaf 1597547)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 123158724870216))) (.fork (leaf 13422649416) (.fork (leaf 13422714952) (leaf 16309092424))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117661971955796) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 14228021332) (leaf 123159664394326)))) (.fork (.fork (leaf 14362173526) (.fork (leaf 14362239062) (leaf 1794155))) (.fork (leaf 1794163) (.fork (leaf 15033262176) (leaf 15033327712))))) (.fork (.fork (.fork (leaf 1990763) (leaf 1925235)) (.fork (leaf 97) (.fork (leaf 1275158531) (leaf 13087318147)))) (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (leaf 108311090339971) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)))))) (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 118480929112868742923075716)) (.fork (leaf 118482109776551452888604806) (.fork (leaf 118482109776551452888604804) (leaf 42334217674757)))) (.fork (.fork (leaf 119691183188128672001376388) (.fork (leaf 43432789794823) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 83418980732527781374738436)) (.fork (leaf 99516339626117) (.fork (leaf 122108149311589196837830788) (leaf 47830836371463)))) (.fork (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 122713866609000723063652486))) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 3959660571)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2080595979) (leaf 85837127663781805736230924)) (.fork (leaf 52228882915343) (.fork (leaf 86441664369572614550765582) (leaf 106113677910169)))) (.fork (.fork (leaf 106113677893785) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 55528894275589))))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 57727112241189)) (.fork (leaf 59926403964941) (.fork (leaf 59927477723173) (leaf 59926403915789)))) (.fork (.fork (leaf 59927477723149) (.fork (leaf 130304007577765) (leaf 129363770408739961713229964))) (.fork (leaf 131403519221927) (.fork (leaf 105015105904807) (leaf 105015105904783)))))) (.fork (.fork (.fork (.fork (leaf 130572843752768134553338000) (leaf 134702322573477)) (.fork (leaf 134702322573461) (.fork (leaf 134702859460757) (leaf 35737953542169)))) (.fork (.fork (leaf 136902151184567) (.fork (leaf 136902151184565) (leaf 96114251522628260181950494))) (.fork (leaf 8657575997) (.fork (leaf 12953575609) (leaf 12953575601))))) (.fork (.fork (.fork (leaf 12953575585) (leaf 12953559225)) (.fork (leaf 12953559201) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559265) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55530505150469))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117111747289221) (leaf 136617030286625992909299906)) (.fork (leaf 1630279) (.fork (leaf 47834057990151) (leaf 127007083520135)))) (.fork (.fork (leaf 99135164195684672269221896) (.fork (leaf 128107132035269) (leaf 128107132035209))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 138430640403998419151503498) (leaf 59928820162629))))) (.fork (.fork (.fork (leaf 59929625501773) (leaf 59928551661581)) (.fork (leaf 59929625468941) (.fork (leaf 61028331806791) (leaf 61028197556295)))) (.fork (.fork (leaf 61029271330887) (.fork (leaf 61028197523471) (leaf 61029271330831))) (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 102762974726248130400632900)))))) (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726246480931749908)) (.fork (leaf 134704470319253) (.fork (leaf 65427317907539) (leaf 65426781003847)))) (.fork (.fork (leaf 103367511432038939215151174) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))) (.fork (leaf 135804116164759) (.fork (leaf 48934106603545) (leaf 48934106505241))))) (.fork (.fork (.fork (leaf 48933972287513) (leaf 103972048137830297584173128)) (.fork (leaf 103972048137830297584173080) (.fork (leaf 103972048137830297584074776) (leaf 103972048137830297449857048)))) (.fork (.fork (leaf 136904298930391) (.fork (leaf 136903762043081) (leaf 136904298930389))) (.fork (leaf 136903762026697) (.fork (leaf 136903761928345) (leaf 138003542139035))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 51132995575837)) (.fork (leaf 144474900589715786290544798) (.fork (leaf 123710025113761) (leaf 123709890896033)))) (.fork (.fork (leaf 145080544100153216969933008) (.fork (leaf 15369789635) (leaf 15369789603))) (.fork (leaf 15772475619) (.fork (leaf 15504007363) (leaf 15504007331))))) (.fork (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 15235309731) (.fork (leaf 125909316706469) (leaf 1908841)))) (.fork (.fork (leaf 62129454243913) (.fork (leaf 62129454227529) (leaf 147497805479605312215908520))) (.fork (leaf 138004750229731) (.fork (leaf 148707174052606756504830124) (leaf 70926084202605)))))) (.fork (.fork (.fork (.fork (leaf 70926084153425) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 68727329300565) (leaf 64328208916533)))) (.fork (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434528969722038816768052) (leaf 136905641205941))) (.fork (leaf 69826975162455) (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942))))) (.fork (.fork (.fork (leaf 113038991888536552793096246) (leaf 136905775308983)) (.fork (leaf 136905775554793) (.fork (leaf 152334099125940578825339064) (leaf 8389615723)))) (.fork (.fork (leaf 8523833459) (.fork (leaf 17114816755) (leaf 69827243663455))) (.fork (leaf 141304358969537) (.fork (leaf 141304224751809) (leaf 4243715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227333) (leaf 4243717)) (.fork (leaf 4210951) (.fork (leaf 4260121) (leaf 4325659)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127))) (.fork (leaf 4276517) (.fork (leaf 4276519) (leaf 4292909))))) (.fork (.fork (.fork (leaf 4358445) (leaf 4358447)) (.fork (leaf 4276533) (.fork (leaf 4325685) (leaf 4358453)))) (.fork (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4342093))) (.fork (leaf 4309327) (.fork (leaf 4342095) (leaf 4211027)))))) (.fork (.fork (.fork (.fork (leaf 4342101) (leaf 4325721)) (.fork (leaf 4260191) (.fork (leaf 4309349) (leaf 4260199)))) (.fork (.fork (leaf 4325759) (.fork (leaf 4424069) (leaf 4473221))) (.fork (leaf 4473225) (.fork (leaf 4505993) (leaf 4424093))))) (.fork (.fork (.fork (leaf 4489649) (leaf 4522433)) (.fork (leaf 4473301) (.fork (leaf 4473303) (leaf 4506083)))) (.fork (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4489709))) (.fork (leaf 1531915) (.fork (leaf 1794187) (leaf 15033524320)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16643981323) (leaf 11678146606)) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 13422977096)))) (.fork (.fork (leaf 14228283476) (.fork (leaf 1794195) (leaf 15033589856))) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 94568200896536))))) (.fork (.fork (.fork (leaf 95667712540696) (leaf 116558433779736)) (.fork (leaf 117657945423896) (.fork (leaf 123155503644696) (leaf 136349643374616)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11678277678) (leaf 14362632278))) (.fork (leaf 1794211) (.fork (leaf 16643981347) (leaf 13087637548)))))) (.fork (.fork (.fork (.fork (leaf 136350985551916) (leaf 11677884462)) (.fork (leaf 136351119769646) (.fork (leaf 136351522422836) (leaf 136351656640566)))) (.fork (.fork (leaf 15033917536) (.fork (leaf 16643981371) (leaf 14362894422))) (.fork (leaf 1794115) (.fork (leaf 15033983072) (leaf 1925187))))) (.fork (.fork (.fork (leaf 1925315) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 15772221512) (leaf 136352864600136)))) (.fork (.fork (leaf 15772319828) (.fork (leaf 136353669906516) (leaf 136353804124246))) (.fork (leaf 15034179680) (.fork (leaf 1925339) (leaf 1990875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772418144) (leaf 16309289056)) (.fork (leaf 136354475212896) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 37716295688))) (.fork (leaf 39193231434) (.fork (leaf 39461732434) (leaf 39595999320))))) (.fork (.fork (.fork (leaf 40133034092) (leaf 40267268206)) (.fork (leaf 40401535092) (.fork (leaf 40535769206) (leaf 4964915)))) (.fork (.fork (leaf 5046879) (.fork (leaf 5128809) (leaf 5210739))) (.fork (leaf 5292669) (.fork (leaf 5374599) (leaf 5456529)))))) (.fork (.fork (.fork (.fork (leaf 5538459) (leaf 5620389)) (.fork (leaf 5702319) (.fork (leaf 5784249) (leaf 48189956681)))) (.fork (.fork (leaf 5964495) (.fork (leaf 49666531917) (leaf 6144741))) (.fork (leaf 50471936591) (.fork (leaf 6226671) (leaf 6243057))))) (.fork (.fork (.fork (leaf 6308601) (.fork (leaf 6324987) (leaf 6390531))) (.fork (leaf 6406917) (.fork (leaf 53156618839) (leaf 6488847)))) (.fork (.fork (leaf 6570777) (.fork (leaf 53962023513) (leaf 54633194075))) (.fork (leaf 6669093) (.fork (leaf 6677085) (leaf 98))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 20 (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 4 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨extraU1, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [23, 17, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [23, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 43 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 23 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 0 (by decide))⟩⟩, ⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 13 (by decide)), (sz.holeEC 14 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 18 (by decide)), (sz.holeEC 19 (by decide))⟩, ⟨(sz.holeEC 20 (by decide)), ⟨(sz.holeEC 21 (by decide)), (sz.scInitC)⟩⟩⟩, ⟨⟨(sz.scPropC 1 0 (by decide)), ⟨(sz.scPropC 2 0 (by decide)), (sz.scPropC 3 0 (by decide))⟩⟩, ⟨(sz.scPropC 4 0 (by decide)), ⟨(sz.scPropC 5 0 (by decide)), (sz.scPropC 6 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 7 0 (by decide)), (sz.scPropC 8 0 (by decide))⟩, ⟨(sz.scPropC 9 0 (by decide)), ⟨(sz.scPropC 10 0 (by decide)), (sz.scIncC 11 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 12 1 (by decide)), ⟨(sz.scIncC 13 2 (by decide)), (sz.scPropC 14 2 (by decide))⟩⟩, ⟨(sz.scIncC 14 3 (by decide)), ⟨(sz.scPropC 15 2 (by decide)), (sz.scPropC 15 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 16 2 (by decide)), ⟨(sz.scPropC 16 3 (by decide)), (sz.scPropC 17 2 (by decide))⟩⟩, ⟨(sz.scPropC 17 3 (by decide)), ⟨(sz.scIncC 18 3 (by decide)), (sz.scPropC 18 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 19 3 (by decide)), ⟨(sz.scIncC 19 4 (by decide)), (sz.scIncC 20 4 (by decide))⟩⟩, ⟨(sz.scPropC 20 4 (by decide)), ⟨(sz.scCapC 21 (by decide)), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x15302534029a1e4c0e4d8193069341498049b871303134089a084c004d87e303e340f18371bc1718071a1d8d06c602c6c1318031a1e8c0e8dc0d18351a0a8c028d8723032340918111be008c1f0d078681c306c360b0c030d0e860686e050c090d0086878303836060c1a0d05060106f0e060606810341018001b0ffa07fa81fd06fd705fa01fa877d037d605f419f504fa00fafc3de81dea06f50d7a057ac05e839ea0cf404f5c11e801ea1f7507ba03bac36e816ea03741d75e0d74057504ba805d079d60e7406750d3a053ae02741c75063a023ac10e800ea1fb40fb5f03da0dda82ed407683b6b06da02da826d006d70f5a075a81ad43568156b015a0e5a832d012d7822d002d43e6a0f34073586cd02cd406683a6b834d014d41268026b0f1a071a818d068d7f051a011a870d41868086b041a001a87f503f5703ea0dea82f5407a83bab06ea02ea82750075787b503b540daa1ad40ad580b50735419a809ab8235003543ea81eab03aa0daa82d500d57c3aa81aaa055504aa00aac3ca81caa06541a55c14a804aa1c55062a022ac10a800aa1f940f95e07941b9505ca80e5076560d94059504ca00cae1e940e95034a0d4ac1528052a1c940c95f812502254012a1f140f1581c506c541628062b8745034540a2a091401158785038540c28342bc1428042a1c15060a020ac1028002a1fe40fe5c0fc837ca0be403e58779037940bc813cbe01e41ee5077281b906b960ae402e50e720672e04e408e500720fb2c1ec80eca1b640b65e03641d6506b281590259601641e6507320332e1a640a6501320e32c18c808ca08640065fe1fa40fa503d286e902e9603a41da506d202d2e09a401a50f5283a901a961aa40aa501520e52f065202528229401483e4b0792039286c902c9701920e92834901496092401250f120712f818906894144a02241c258309010941048004b87f103f140f8a1bc40bc580f1077141b880b8bc1388038a1ec507620362c3588158a02c41cc5c1988098a08c400c587d103d140e88368bf05a201a2875141a880a8b04a200a287910391703220d22829140488388b0622022282110011787e103e140f0a1b840b8580e1076141b080b0b8261006143d081d0b03420d4282a100a17c3908190a048504420042c3e081e0a07041b05c1608060a1d0506820282c1208020a1e040e05e06041a0505028081070160c04040504020002e1ff80ff903fc0dfcc17f007f21df80df9fc0bf033f209f900fc0f7cc1df00df21af80af9c05f039f20cf9027c047cc01f03ef20f780779e1b780b7901bc875e035e60578097900bc0f3ce0e7806790d3c053cc04f038f20c780479f043c003c87ee41f700f730ddc05dc80ee076e706dc02dc826e403703d73075c035c86ae02ae780ae072e4197204b808b9802e07ce41e700e7386ce02ce406703a73069c029c824e004e7e1e380e39031c868e028e602381c39061c021ce083800390fec83f601f661bd80bd901ec0eecf06ec02ec8276403b03db3076c036c86b602b67016c0e6c83360136608d800d90fac07acf81d606d6416b203581d5983560156412b002b38796039640cb034b3052c012c87160316781160216400b21f980f9981e606e64173007338766036640b30133300cc0f4c83a601a67fc3530153202990e4c064cc0930113200981f19c1e300e321b19058c018cc3a301a3205180919e01181e19070c8186068660a1802190e0c060ce04180819000c0ff4c1fd00fd21be80be9f01f40ef4837a40bd013d300f40f7483ba01ba70d74057480ba439d019d302740474803a07da783da01da436d20b680369875a035a40ad012d3805a079a41cd00cd30d340534809a071a7e0c6804690434801a07ea60fa807a90dd405d4e03a81da906d4816a026a601a81ea907540354f0d54055480aa43950195302540454802a07ca70794039486ca02ca603281d2906940294f824a004a43c520e280629868a028a404503853830a010a4105200281fc983f201f2437901793c07903b920dc902e404e4c03903d920ec806c9c3590159202c81cc983320132411900193f87d203d240e921b480b4980d2075241a900a938252005243c920e48064986920292404903893c18900892084900240fc4c1f100f121b880b89c07103b120d8805898262006243d101d13e06881a89054480a2072260c88048904440044e1f080f09038486c202c2603081d0906840284f04840084878241c100c130d040504808207027060402048202000261ff00ff103f80df8fc17e007e21df106f802f8c13e003e21ef00ef1c0de035e20af101780e78c19e009e208f000f1e1f700f7103b886dc02dc603701d7106b802b8e097001710f380738c0ce034e20a700271f0e380638811c410e000e30fd807d881ec06ec705d801d8876c036c605b009b100d80f58f0758035886ac4156005630e580658812c022c700580f9883cc01cc61b300b3101980e98ff06980298824c402603c6307180318868c028c701180e18830c40860106300180fe883f401f4786f402f4407a21dd00dd181740274403a03da383b401b4435a015a301680e68833401347c11a001a21f5107a803a8c36a016a203501d51c1aa00aa2095100a80f28c1ca00ca21a500a51e02501c51062881140214600501f9107c803c8e1b900b9101c80ec8c1b200b2209900191f87a403a440d221a900a9180a407244192009238224002443e220f10071186c402c4406203a23c1a200a22091100880f08c1c200c221a100a11c042038220c1004118204000443fc01fc3e07e01be105f080f8077860de005e104f000f0e1ee00ee1037086b802b8602e01ce106700270f0470007087d841ec00ec30db005b080d80758706b002b08258005861e600e6103300d30fe0a6002610e30831801186086000610fd007d0e07a01ba105d080e8076860da005a104d000d0f0f50075081a843540154301500e508328012870450005087c803c8607201b2105900190f8748034840a42092001218788038840c40344382880088438420c2004218208000843f801f83c0f8037820bc101e00ee0c1b800b8209c001c1c3d801d8206c01ac182b000b0439801983f02600460803043e801e8303a00da082d000d070ea006a081504128002830f20072081900690782900090438820c4004418210001043f001f0381e006e04170007030ec006c0816002607c03003d020e8103400d40c150005021c800c81c0900110200801f0183c001c0436001603c06003a020d0102800480c02003c020e000601c3400140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f831be4c2f544f9333e104514ef261896097095e4c282c16d533c98be187d62479317c31c384f7261b16085b1a388254a4b9329c916048e1c253931f5305e18af047d4217d29764c38ac18362bc1066c4eb261816089a9564c216c12b60c0b07858292c18962b489264c200411e20d810728825441be21f8f05278a7c24e933e3113988ad265262097099a4c30f43fba3d4984a98b5267e2208a29aa4c394c16fa085b060583c6a62930ddb05ed831ea7c930e1307294b9261e620e129b24c254c147a1fe89d24c302c2f152a49876882b441ac52249866587fa278930a210fac4b1261b8a0bc304918226c1d360c0b06858292c17562931063249e263ea60bcb04158302c1a16089b0fad893426b131f5304998311453130953060c8216c18160bca9744c202411ca36610fbd4ea263ea6174b05ad85f4c188a1f8505d44d2263ea60a4b06a58302c1e16089b042d8236c124609531d84c2f0c126617d29984cfc4412a523098fed85f6a7a130d590bf44b4266c0208e49a84c25ac1e160dcb0ff44a4265d620e2a9884c23c4138a0d250bf8824241165260984e18b02410b60c0b0715835a411b12c098fa98394c12a6097d0409823641c56092b06058282c4de20b5b1c184afc63ea6080b07058302c1216085b137885d6c586129f19798829c263e317d30409825ca7de3084906324bbc63f020d310bf849bc61136085b0491821f41ca522f18fa98fdc41246087d05618e3c61ca628f18be98216c41e30c0b06ad4fdc63ea6089b054d8302c12160d5b052d85f4c10260e5296b8c7e2419b135718fa98202c1c160c0b04858226c10b6175b0491899c61ca61fb30be94a9c62fa60f0b046d489c61b8a0bc31c384b1c659a21f529a38c318c14c60dd09c38c33641c56092b06058282c1136085b050d8248c5763095319d8c5f7415b923b18fa985f742f4617d312d8c37141786092318d8c336411363eb18605838aa5d630c0b044d89ac62f860af507914aac63ea60a4b04a58352c1816090b07858226c10b60e1b046d88b427e630f19060c4bcc6506209c31398c7d4c2f161f8b06258302c12160f0b06ad82a6c12b63c309498c23c413920ac90bf84f8c63ea60a4b06a58302c1e16089b042d8236c786309231618c394c12a608131c18c28cc2fa528318bc58a244189628d1078585f7412b609529de8c23c43ea60e090484831941b8a17d30bd18838273a31f5304058382c16160c0b048583c2c1136085b0bad8246c45a30953056e8b3462fba17a31268c248c71a30bc30be94a3463ea6178b0fc58312c1816090b07858306c1ab60a9b04ad82b741246095305e18e5462f4617d294a8c242c1c35315184ce82af47b213e51938882a6a5ca30c0104ce83c54162a0c4104ee826841b420e350bbe87f6410720b39070c4c146165a0bd50435839ac18160d0b060d8396c67230add06318254a7b2309bd05d94b6463f4608b29ac8c21a43f520ac49cc8c3c2c1315299184008382c1d963e919a1087e025d230bf513484da4618360adc9348ce304438223c11948c222c13160c0b07858306c1ab6099b1f104a24615ba309186058306a412309231f88cfb8414b52f11850982b726e231fa304a949c4612161f8a9d88c314c13960d0b072d48c4612160a8a9e88c32345a232511062d4d4461816085a9288c282c19d5391184698288c7941311186a182eca4223090b1f08c3b2c2fd12e118fed835ea6c23099d0fbe85df419e52a11944087dc41972097907184b04611a61f7b077d8276c1c760bc70bf38275c11ca0e9d054e823b46ac12be186ea8cf861536090b05354f7861816090b060d82a6c73c33781056e4a7863fd208a310f0c3b2c7dc3090b054d4bb8619e208d3067d87f1c102e0ed7153082024153a1f49068e823941b6608329870c7f1c11c920e18bc1822ca7ec30dd50bf4825ac1e160dca9db0c302c17960e2b060c833627ac30a2504194b58611e608e49ab0c23cc1065256186788234c1a3a1f4904198239419ae366184ed82f1a4cc31fdb040b4e9861a3a08329530c205c1dae3601074e4f186133a0d170bab8277470c30d530fbe85d4a60c30c45045948186100208f10730825842f2127a18fa98fe04778208a299d0cfe042fa523a1847887d4c2fa608db07858352c1dc217f098d0c282c12561f589f50c386c1216175a9b50c33c411a61f7b05fd8335c5c4122a184ed85f9a79430cb307a14b2863ea6080b10508870271431f5305258e30441430c0b054183a0c4e01372184ce834f4197a17529590c37143eb133219fc083c8c7f8208a505ad87d6c14160d0b0495820ac7d013e219fc0890825c43080904198988615620e2504644a8861002340104784888610020e81067b89082684309690bf4490863ea63fc107418af04608217d29fe0c7d4c1a460f2305418ef0613e617d295e0c7d4c1d06254091e0c200411e22cc10fc08244410a2214106e485fc243831f5304058382c16160c0b048583c2c1136175b048d8cd02598308f11720885042fe138c18fa98292c12960d4b06058242c1e16089b070d8236c66833f810be9827cc60820f2312a0c270c15b93941867885f243f92080890a0c3b24162208509720c37243ec20c509320c5f0c1e453a41873d835ec13b61fdb066b8205c68833601054e4910611e21f5306f885f4a608309f30bc18228a7f030ef305e183c8a6f031f83045149e062ee21f7104d88ce0618620c4091c0c5f0c11220d230bba8960611360c0b0bb54a606142a0bd498c0c302c15d5218185058326a7d030c190fac4ba0615ba36818fc08246c1e160b0a9540c32241d3932818fc18348a450309db0fed83b6c1af624818620826c42ee12881860085f6c1af60c41075885dc26e0309db076d49c0611360d229d80c281412061fe89980c30042fb60d7b0bb887dc41d62390184188310252030dc505e182b6242030b25079c836e25c030e39044c4d806600208d29300c30042fb6084704a38310419720831073c4d0063f0217f107058242c1295300185f985fcc1065) (ReplayFast.packedGroup 6 0x271105384c6d63eda080890dac298c1b522228975acaf84114536b598c08216a4d6b176106284ead618160ccb0bf44cad6100208f10fa98a3541e4a0ea5196a8a0d413020e6104b0835842eee0e01109a8b4d41b3a17dd0bc188aa25a6b1f5317648302c10b60953051989722426b383517648302c16960ccb06158226c10b60e9904918254c539208631b6c4e0d61b3a23c8941aca4c414960d4b060583c2c1136085b046d8254c3ea623a90541828cc2fa60cf51fc04e756123a080894eac33c411a61fc504128202410660efb071d8275a55ab09db066b4cb5610020e29049482cdc526217c318d08392a51ab080113aa834041902085d04ae8b1124eab1f531cca8be5464aa369507418360c173a0c5d04918d29411360a9b06058242c3f160e7104b887d44678932558400823c412c20d610bbb838041e023be916228270c41222c0897cac200411e21f5305418da5412c20d61070083c0477d2260916224e65610020ae5058082a043f3a0e5d1c9c4da5610022f310738825c44c2a1f511df48d29413862bf10fc0824841a420c211aa48204c7c2a23150605838ac4a2a08d8918ac7d4c10b609530519884624a2b1f5305e58356c18322115852185f4a7c2b0923054d8242c53212615840087d4c70ca24e51ef28fce4589217d314e285e8c46720e4105a08bf1417960c1b060c8af041332092311f2c860414553de58400823c46b12348911788d5c44f1217f118348306416621f81058c83d04695229c9056e8248c75920c1a9272c7d4c70522365059983c647e620bcb0605832ac10b60e4504dc8254a46cb08f10fa98fce44f4a0c0b052582f2c1c560c1b056d85fc418320add15e0827143f120c49052182b642fa6097d04b94e196764a2da51f9c89e94181633c50bc1892924f4b1f5307558216c18ca095306e28e0c25b4b08010fa982ccc494a0c0b06cd8216c12a609b90bee8358c53920ed11a528afc458122ca5861087e02694b3cc515ec4929611e21f5305258356c678a17f10be9836743f1222709d92c200411e234251a4485fc41a621f890598896c4744a0c0b04058cf143f020d9d07a08f6a2744b1f53042d89bc41ca6095304998eca2684b1f531f9c8b1242fa629c50bd18cf145f8b0c0b075589bc418ca09c518144cf1611e20a4b07158306c2fe22bc104e28b5c2538b0953042d8316c14b60c0b05058242c14960cdb06d58c42418c93cc5840087d4c19020a811aa282a0c1d060ed304918226c15360c0b048585e6c3f160a5b07388b9241ca53545840082b745e620c1b050d839c418160a0b049083cc41842085b049587e6c52023e489622c2004620a0ae513c28af641c5209290bd78e3e455f22c8493c2c200411e21f530740825841ac21777057882b745e622271060d8386c12e20c0b04858362c10b6175b04a985f4c161a27d89642c20043ea62bd90514838a4125217af1c7c8bbe41b8a3df916828254c146617d31078884625a0b1f53042d8941618160d5b1482c310c2fa5310584008e4e414520e29049482cdc2f5e38f9157c8bbe41b8a2405060588922480b08f10fa98356c2fa633f904a98316c55920a0b04848336c51b133f98fa9828cc7bf32f2911d44b7e6148e0e4704ed82f6c3ef60cd70be38e5045a112ef9863283aac18160e2b19e44abe611e21f53069283824148a09711fdc85e2a71f308f11abc8254c10b6095b060583c2c14960e2b062585fc41ce209c50fc485d626af308f10fa98d1e412e2178b0fc58302c12160a4b07158356c1b5617f104e287d6476120c649a3cc7d4c46723cb90692826e477723fb98605838ac1ab638d10fac4eee611e21f530bc5832ac11360e7107228aae42fa60b5b046d8282c1e16092b06a585d643f1217f0955cc2f0c1c860922915cc2ecc10653cb98fa98fce42fa60dc505e1831943eb23eb107554fce611e20d5b046d8302c1e160eab06a58d36246731f530fd1824cc10c626d906e84e4e6100208f10fa98ef641302096106b085ddc15e20add1798889c418360e1b04b88302c12160d8b042d85d6c12a617d30fd189f6610c60dd09deccc76457b308010fa987e04101639d1060582a0c1d06089b04914c766100209e5055f833d461b136d985d487fa24db308f106c582e2c18160a0b0525826ac69b317f104e28319271b30c91066c4a366188608b2986cc7d4c5cb20953042d8296c1cb60c0b04858342c1ab60dab054d8272c11460f231fc085f4c16663d0906324b96611e21f531d0c882644f320c0b0bc58226c10b60e711fc08394c2fa608db07858352c5f3317f105988eca24f3308f10fa98292c1c560d5b0bf885f4c138a0bc31fc08326c15360e9b05058242c1a160aab0fc583b2c17560e7104b8831943f1209b9066c87fa416320e44904cc23c43ea6211906058356c2fa60dc51fc082a6c1d36090b068587e2c175609710704831924233178b06cd825c419a208d106b14e8663ea60e3305198228c19360a0b05b582ad248330801165087e02503308010772827942f86089107918960416e93be986ce82e742f3a1f9d042e89324506239d10738825c456d20801047883c041e62306907048fda412a6085b062d8296c18160a0b04858356c19b60dab1de84fda62f4617dd17148b12476520e5295b4c200411e21f8104b08358415e2227113348298c18c623b106e88356c18160d8a9334c7d4c12a6085b052d8302c12160d5b054d85f4c2f0623a89434c22e413f13069840083c041a62302897d4c3b6c2fb609db0fed85f9c1dae344091d4c5f0c12453da98400823c43ea628310738825c43ea20b41181487e24166234a90bee85e0c705222a984a9889c451e12ca9907885f4a695325290bd18b8a41ca63b2905e18248c5e530a9b1b94c242c4e530ecb0ff44eca63ea617d3070982d6c14161f9a9694c342c13961fe89294c200412a6222904ad82d041e163bc89714c216c14b60c0b04858356c15362c709114c254c127a0c5b050582c6a4853399104cd4e0a62fba084314c44c0a611e22ab10bf84ff2613ea)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf0b04458352c58ea23a10fc848d0e3ea60e4d0717827e454ba1fe30bd98e3c262870c0106788d00c68fa08090fbd833ec13b61fdb073d85f6c3ee2240306204910e18020cf11ec18d00c68fa08090fbd833ec13b61fdb073d85f6c72021f709ec1c33c411a61771073d835ec13b61fdb0fbd8335c3f8e080905c48309411ca094505a2820bc106617b3113e8f6f41145288384d687eb4175a09af055783abc140a30bd04a987e8c17ca2ffc9e81c5d442fa20a2f04028e7f272070c010469826b4483a0c4105e887dc4423a0e7b1d2082bb413b60e1d197a4b00e128a08e49a01c3ac41c5d24038ba8830c473fa0eae9801c218c45fa21fd04a94bff63ea60b95056a821ac14d60c0b04858356c153617d312fec370c1e4539fd87318a7f612a61fb910fec316c7dfb0a0b04554bbf6180209a1065087f6275fb0c4304514abf6185e0df5127e48bf6100a08630fc282ee269fb20fd0be9493f64c820a9b048583b2c5af920fd85e18ac827efb1f53058885d641c56092b06058282c11360b5b173e4b5f6140a0de89abec7d4c14960d4b060583c2c113608db173ec228c7f022904933ec30042ee21f7104588e40244fb0d8504a28aaf4105d347d8658838ba48fb0cf10469835241c4a1771073d835ec13b61fdb066b8205c677b083311dec5db419393dbd847887d4c148617d306ad8236c18160f0b06158352c2fe20ae1042282262557b08f1044d8326c18160a0b0525828ac2fe20ae117004c2f61cb60d0b04e5837a25e7b1f5305e985ddc3f1e23b505bf82a6c73ba090b060a829ac17a9393d86d282c943f22088b05458262c4e1a0c0b048583c2c1c560c1b06ad8296c13360cd911108304c158633b104294ff7615363cdd04858304c5ae93bdd843e82b7257bb0801042d8296c1cb60c0b04858342c68b939dd84008226c1536099b06058242c1e16080b0525829ac1316305c916ec22f413b93cdd8fa98226c15360c0b04858356c14b637110be94fd764eba0c0097aec288410a1375d84c587e424ebb0ad7076b82f6c3fb617fb0bed831046abb08b105488232272bb2a9d07298254c14260c63056e8306c1816086b1c264a976133a0cb104fc82be417fa09929a2ec202c14960a8b07358c1763f022c7506ea8388410a1379d8400823c414520d2905fb824bc145e0eaf04028398c12a6085b062d8302c14160a4b045585fc413a21fb8954ec216c771a0e5a914ec5f8c78c13c9d859688232593b0a17071d8209a493b0d4904724e276133a0c35047e824d2413b2c1d06004fc762f7e0e2d0fdf4dc7619e20edb0bed8276c3fb60e7b0bf3833ec3ee2342d074e4e4763f320a59188ec3af41685211d8fb88b84454c12e1d860087eb43ee21771054e82f0417620ecd061a4b07615820dc10fcc4907619e208d30bed8bea43fb60e1d067d83b5c54c23e7504044afb611e21f530642837cc18c92ded98488ed326bdb312d04548c1b458e929ed865c839e263db0e7b06bd85dec13b61fdb071d8385c19ae0817046b8e73279db080104788202c149638ed984687e0251db09e1072183a6241db088b05458262c1816090b07858306c1ab60ecb04cd8b3d46adb3b4d0ff489c341e46316d8bf4820f414fa0adc9736c3c9c194e0aa704ed87f6c18760e17066b8205c3eae39cc9236c340c1da9386d85fa834fa50db0d1104284c1b61496094b06058242c19960e1b1da687fa2575b3ab504054ceb62eb62cf491d6c342418c93dad853e83c8a5b5b080b070582c2c1816090b07858332c1136175b048d87fa459ea2aad856e820f4114522ad84008306c12360c0b07858222c1616244d0628482b610160e0b05858302c12160f0b044d85d6c12362cf51cf04b4b61116270d060587e0c6d21292d87418348a625b08a904708e4343fd12e2d84ce828ec485a0e3b078182c0c162e09dc9e16c3b0c15b92c2d852585fc2685b0c890404490b61db617db17d48276c3fb60d57076b8edd454c127cd956682002779b231107654af3616421f8099e6c25c47eea09ca9ee6c2004145209291646820ba739b099d0bd683a74153a3b751766c2c0c1e0609dc9366c21b410621f709566c202c40ea1f809166c292c12960c0b04858332c1c1628cd8bf4820041ad23421056e896d43f01274d844982772769b08031b7a4ad361e16091b056e48d363ea60c1b070d8302c1216089b0bad8fe04422a27a09f26c22a43f012e4d8fa982a0c1d060b229d26c292c109620f507384893613963f7507384b1361a22244c9a26c5f741145244d867087e02709b080105ea83754551a0c15062a8da026f1b1fdd063e82b72771b0c0b06858306c1cd62a8c9ec6c23c43ea638a10bf8885041116098b13868302c1e160a4306ad8266c67412a8d85ea83754102a0855056e4b2361c8609e1062882a64621a0c8a9846c38442fe1208d84c7839dc4d220a1e9b86c5f0c2fdd270d84458262c18160f0b06ad8266c75e92d0d869a829d26a1b0f1104284943615da3a0c9c86c3b2c46220c509886c282c1455210d8bf485f4c41e20cca9b06ceb241495260d86058222a741b0f1d064e4a83611a60edb0bed8276c3fb60dd7076b88ae2701b1f6d044e8c036181a0dcc9006c288c1b1217e10ffa4dfd610662ad50bd34efd61c8609e106288222c13160c0b07858306c1ab6099b167a82c8c114617bd1b7ac280c15b926f5878885fc275eb2cf504514abd63fb60ed6997ac335c106522f5879e87f0279eb1fe50fc04b3d63ea60ef31de0493d618160ada9c7ac34c43f0128f586a9823e41af120f5859885fc27eeb0d0b04254bdd63ee60f1c9bbac38741065277587218228a76eb08d30ba982d4c15663d7585b9820ca5aeb0a5b07294d5d618020ddb0723831041d820ac1073c4f9d615da0832973ac326c11453675849e8346c16360c0b05058356c193624d0963ac23c41b920ec90bf84e1d61cf609db06a34c1d674821770903ac20043ea60e2b060d82b7457820d831e2483362476b1f53054183a0c124535b58631822324b6b09a90ff44e6d61536) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e1b1a8d8dc6c59ea08a3175a8226c2f2a28909b8dc356c2eb60c0b0485821ac1c360dd50bca82b726a373e1b167a8356c1816086b0bf282f527c3717e51be44b86e67d6221a9b0dc5e0c3fba17dd05ea8d5ac63d5221b862187e0c15ba2feb060d8386c50370c0b04858226c2eb63aea97f5c7d4c6fd70add070d8efae1216175b11b94cfae3ea639eb0561831f41baa250504354e7ae63d6179506ea4c7ae10d60a6b06058242c1ab60a9b1d75cb3d41e452aeb9fb88882a65d70add1eb98be8c18352ceb8fa985f4c66c60c0b060d8a24c15ba09531f888c1026ed70d5b0bad8302c1216089b042d8386c576208a29ab5c7d4c10d60e6b06058342c1ab60e5b0be987ecc10a5266b87618370c47552a6b8600826743ee20e7b04bd835ec13b60bdb0fed83b6c1c2e093b066387f1c188209dd04728d6443f8123ab901585f4a7b570bd51bc6837526b57212b10d58302c14962c751355486ae10d6089b19b18a604441526ab8fa98306c6e560bd50535839ac12160d0b054d8396c1e460e5304a987ecc10fa28929b95c200466920d41056e831441516098b048583c2c14d6099b06ea831f41e45212b8fa98af7473ba0953045183c8c146617dd1eb9488ae10b60a5b1615c302c12160c1b06ad82a6c5295302b876183c8a40570d5b0bad8302c1216089b070d8e78257970a2318e58327247970cf104ce8288c1a3a17491d718386452c531cb85b687fd2439717d906ec82a841d2136cb86008267414460c4104ee822e4110638cb0492833a41bf138cb847485e841db217fc9065c3004133a084d0fc6826f47a960d8904e087ed41d293d4b846983acc1a8a0de292a5c2b7415860f2294a5c3c8c62971f5306e183b0c2fa63041056e4992e19e23f8b040487dec1df609db071d85f9c13ae0e9d054e8e22c11a5204b84d883c727f170c010bed835ec2ee21f7104588ce0267173afd0be948e2e18020ac1071882db41021258b86788321c150e09db05ed87dec12f617c704048ea2e493a17709545caa043ee1328b867883c241d121f71074e899841af5388b8bb682e3410660b7306a94fc2e3ea6089b054d8302c12160d5b052d85f4c12a60e5304318842c128a176f1705833ba4217089f074f8b82e142628929b05c390c4f4608a3051e8a2441135220b9eb983c8a78171f53055183a8c14a60df316a44a02e1be63cdd04514802e12de176f0777827bc19ea0e6306f98e7cc12a523f3870c8361c1b2e29629af9c2f6c1bb525f38bf18354a73e7085b052d8c7ce1816090b060d82a6c6de708a3079187e0c78592af396798254c1ca60a6317884b3ce18061ffd056e493ce6aa609f69c79c200455920e7115d182b4471e92f7385ed82f5a6ee717e7074e49dce18260a5e9db9c33145dc52b7386058356c46e70dc30be94f5ce3ea636730be98356c2eb60c0b04858216c1c363bdd07294d9ce3ea60ac30fd982b746b660e529139c3aa43fd13c738536822ca58e71f5307158356c2fa60bc306e28336240e71f53060d8356c582537b38400823c41ca20d510bdc4cece12a621fd0bdc4f6ce6cea1f5296d9c20141ca535b39a888306a4b6708f10bc48fbc253670c4b139883c2c10fa095b07294dace3ea6178b0fc58312c1816090b07858306c1536095b1c098394a5167080115098ed4c3f6e088f055f82a041cba39330bd28a4c41c960a0b04658a0d42ed139338fa989f8c127225d304318b74c47a62fd30be98356c16b6175b06058282c12160f2b046582cac2ed2210104688fce25fa71f5306e2831cc2ed20e531a8887d2a47a70c651b89836aa5ba709b91ae9ccf343fd125d3847887d4c12a6085b062d8302c14160a4b0fa582f2c1c560d2b06ad822ac2ed20f3905dc88bf41a4a178505c285f4c2fe20c1905e18e36276a7215304a98396c1a1609cb049c8ec026aa7080104788394412a20c7098a9c210c153121538400823c4127223930728825441aa21f8f1a298f14e141e090507074d14e3ea608631d89836e41d4a0c710bc58312c18160f0b060d8356c12b62c1291c9cfc4c49262c9319498a64c60da293094c9c20045d260921112687fa25d273a9306058332c76013a938fa589d542ed1329384be8394c5a520e5a9649c26dc120a0eb69249c218c72263b009449c7d4c18360d5b1cf14fc4e476a0a9b1b89c242c1d963b009d89c7d4c1e5608ab06058282c18360d5b062d8b04a72271f5306658272c18160d0b060d8356c1cb62c129d09c298c53f92a139a51824e41bd221e111da4b04e53c617d29a09c8a843ef52413849c837a270271fb304098cec4124520138fa9828cc2f463bdd049149f8e3f3e0905044f4af8e155a0ead0bdf48f8e11a60cd70feb8d68a6bc7241d048e8bea273c73951056e4a78e12a60e5305318204c15b92ee3857682eca6dc73e631c31830ba75c708d30fe383b5c454608e49e71c211c1e8e08b9077c4938e10660e2504724a38e3ea60a4b06a58302c1e16089b042d8236c4ce20f2299b1c928c3ea523638fa982ccc12663d489ab1c23c442322f9907384a58e2fb209d904fe8208a7cc717c507174b98e11e21f53044583aac113608510628831941e460a49053988e8270c71f5307158356c69f92063872189e8a7f470d5b17d1ceb241e4537a38fbe827724f4708a311f283262574708f1042d8ab24181608d116164d68e19e6083292d1c304c2fa539a38469839ec1af609db0fed82fec19ae1fc70464823941a3a22a38462820ca79472afd14418e08a6947093910514928e1136085b0451828cc12a520a3867a88c8a7e470ed71791cf9d454c13723847883b147efa357d0bf84cc8e131208e49191c37a47a471f53066583b2c13960c0b04858342c1ab60a9b072d83c8c4c4708a304a98394c3f6638309111c33c411a6098906628908e6eea0c9c9c11c33c43ea608d305028910c145e300318a185dc41cf60d7b04ed87f6c3ef60bfb0fc38351c14ae0cd7040b8202411720b8906128de74468609af048e832741192176d0508820cc2f6617d306ad8236c1816) (ReplayFast.packedGroup 6 0xf2310ab8b2a41135290f933587d4a621f0cf1044483d143ee20e19073d8276c160d2a0f84698205c1dae3a61064e4b03e55d62e069a07c234c546e3ab71b9b82acc1aa5200f86788234c193a0989064487db415da08e51dab85f8c10660c6904128a7b273ef0c0107588268417b209249f7bc234c1cf60d7b1d208276c3fb608f3066b8bc8a79ef0c0106788267411a61f710bb882f442fa20c890fe8831041d3a2a61075885f9c3fb609db053d8315c2eae357b0fbd8361c138e0b531c1b85df451ae1fd304924a9de19e21fc7041387f6c1c760d7b050b8aa2a70ef0cf10444826244239207786788e6dc3fb62567064487db43ee2097b0bbd82f6c1c760857046b897ca736f0d7b062b85d5c3ee2231706a94bade2fe22c75135bc3c443f213ab786788a2dc3fb60d7b0bb883524169208e5164e83272516f0cf10fe38205c11ca1f49064e4dcde19e225611b1b87f6c1af63f8b0bb88352411ca17c7041382f6c1c7608e7050b837b419393637846987f1c1dae24e2951bc33c42eae08d70fed838ec3f8e177b1d454e0de133a3fd706a983b742fc53fd786788d5ec40ce1fdb0fb8832244acd33d785e28935a47af08d304198b75e19ae3197056b4975e19e20d570bab8235c13b61fdb071d83b6c3ef609e7040b85dec3ee2177106448d35e634e3a0c926bc307412e538d784b18f1ca51af0c010fb885dc4634e3c6714ab8328417b13b578678825ec1af60bdb0fed82a1c102e0a5907448327252af0c0104d082ec242af0f2304b9893d411353657876d87dec4cfa0808952bc300419e20ab104d8820243ef60cfb04ed87f6c1cf617db1366831025f2f0cf10bb8839ec13b61f7b063382d9c10120c0d048e85f324b2f091d0be683a341939319784ed82f6c2fce0de71d064da5e18020cf105e385f1c3f8e09db05ed87f6c1db61f7b042b835ec2eae1f710bb88354c64ce0c410458820242fa223178fe885f8a7a2f1771073d8276c3f0e0d4714344a45e3ee22e170bb84845e4cfa17d104044b85e19e229a714404985e142208c89d0bc20146c0d2a178bb88e1d41bf12217861188f8a782f24171ead4b05e11a61fd312864905e10fa0e7d04be83c8c11360c9b054d8266c18160a0b048583c2c1496176b0ba583b2c131632e70400823c412c20b6105ba4bb9e11a60cfb0fe383b5c7ece08329973cb1d445cf08010bf487fe418a20be904288250479da0ae105d44fd9e19e20cb1041282024111208e495b3c27e411ca0c79045c4f59e140a17e896b3c387416aa082c92b3c234c3f8e0817076b823946ac20c9c9733c200417aa08c10ff44e99e3ee231a70bb84c99e186208310bf14f19e18020cf1040482ec417a20c7b1af98310240cf099d073d85dec13b60e3b070b8235c52f533a784ce83b6c147609db071d8355c162e297a94d3c32c4598d31a78600833c4136222c69753c300419e208d3121385fd4664e0c410458826c410120c8904448327411ca20a7847983c727e4f2d61064e4bc9e2ef63627071d82c0c11ae0b529993c33c411a61f710bb8830c417a2080906a482d2411ca0c9d1713c36cc1bd9362784ce839ec2ef609db071d8385c11ae09dd078182d4a484f0cf118f68efea504f099d076d828ec13b60e3b06ab82c5c5d9a0b5295e3c3c8c678f2111054d48f1e2eae357b058182d4a6b8f0c0106788335c1dae09d704ed87f6c1c760e7b0bed83bec3ee217711163c310415622cc785e882022698f0cf10fbd8e7546d4128c78fca83752618f0cf1076d85f6c13b61fdb073d833ec3ee217710fe882ac410112d47867083ad26a8f0801047887ffc1ca20d5105a885fdc171e178f04278393c12020ef1103d83a3c4b0e34870bfc8a11a708f0d0507074a11e5b0e2e07043e83c8c1536090b052d8383c120a0a0f15758218c12a52d879d5d8b5241ca525878756836b43f5a0d8f04c7827dc1c0a2e0715758d81c7fba0e5304518316c4a223dba9a43ce81c6c020cd7076b8276c3fb60e7b148385dc4460e2e071a838cc1e44560e529183c20141c1e330105074d41e14260e0f06d88363a520f09f707028b81c53663d7a9703cf2ec3ea5360785098304c42b53a079d3d83c8c11360a9b06058242c2ed6081b060d8356c3f160a5b056e88fec140a0e5293fdc26c418813bfb8fb88a98419122ee091fdc7d4c1cfa237b040985f4c18660a130fff8363c143a1f75050882244181e34fb0fed835ec2ee20db107074d3ee19e208d3067d87fec3f8e0817076b820cc144a0e1d1310823944446080891bdcf9ec13ed3d7b870282f2449e5357b84ce8345c2eae297b84ee82d4c167a0d529f3dc2f24180a24f29b3dc276c1c2d267b85e487e4274f72c7b04518226c18160c1b1e164b1ee1b86307b0bad8242c1c363c2c983dca4143ea5207b935d8feee15ba0c1b070d8302c1216089b0bad88eee553608a29eddc7d4c1a660a330786496ee105a177105b38c6ee13b60e7a90ddc26c41562390304044daee4cc20c9c935dc3b0c73d53abb8fa985fe47a4634bb1e5dc856c19a632ea9a5dc7d4c55d623630521828cc12a60c5b052d8282c1216174b045582a6c2f720f2305d4829f41bd1253b8fa98e8ec42b60cd319758cd24445609530bee8df2274770d9d15758310c447708a3054d8242c14b60e53073e8bad25077080104788b96c1cc2096105b085ddc1be62cdb06ce8eb6c11460c9b054d8282c12160b6b052d828143ea62aeb04a9838cc1b693adb8fa98281455d60a331e6dc88ac12a52cdb91ad8228c11360a9b06058242c2ed60a5b050287d4c42b60e530fd9821cc2ee9235b8fc18f56e15ba0c1b06058226c1e460a0519b18f5ca42b7376b16754f96e2eb617d2972dc20043ea6349b054183a0c1a46089b054d8302c1216080b053582f541baa1f951e7a4fe6e10022c751cee8350418a13b9b9ed583c8a5737080b07058302c1216089b19d68228a4b37175b048d8c52a5337086b05358c7ac1816090b060d8356c1536314a954dc3c8c3ea6229b862188dca7937080b140d8382a6937)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc9f062087fe480014521860083354d8426a210620820841d6209b12ea093b04bf82522125109e884145a09771f7f83a7af4430e771f7f82a7ad4434bc10678528862efe0a2d067f5488615be0a2d04ef5088610022dad1af687e02d8430c01051187fd42f4e086704ed830ec1db609e7060b8310440960c9cb010c3aa43f714021876d8c65c1bb55fc1847f828b416fd4fc187218200411462b9b054d87e04121608a9139452f061db617db04ed87f6c1cf60c2706d38269c3ee2099507848b432cb8308d3041992d041dae6d410fed8a202e3830b0320a0547061a7e0f3f0516822fafd8308010fc082aa43fd14ec187478263c145a0d8eb360ca9dc8e0208e505e88fbdc3ee14ac1846987f4cf102091312b38bc9c19da6cc1851187fd29983080104788398416c2293f065b5e30610660aed38609830413b970c185b18dc84176560c1960b83c4c5e4e200cafa0c31bcc0816f418bb18338c9681774185a98224c1abd67418bf68855a8e83386104ce5ed0618820c9d115083b6a968308d31f3f820cc3fa20cd718dd87dc2ba831ff9058f5b50611a617d10fb8839ec12f609db05ed87e1c19ae0e47065c820cc3ec60d78a0a0cc6fc16a57e4186008310462920bb0a720c300411a61771073d835ec2ef609db0fed838ec1db60c6705b38279c19ae0817046b8310410660aed064e83c74f0830f1338208354c2ec60c0cb820c3c4c2eaa1fccb020c20041c520929059b82fdc125e17af07178a2043fb61fc7047285f146e460c2eb9c0c267413ba347f070b8245c1a2e0b1705768276c17b61fdb071d839ec2fce0de7067d828ec3ee234d70bb85060616ba2f3d063f57a06133a0edd3c408d1fc16c60aed2d408975c1aa55a81907f8dc8417662a0d06eb82f5c2fae09db05ed87f6c3ef60a5704bd8a45c51fe1f70bc40c33c411a61fd31feb85dcc16e608e50fe38209c3fb60e3b06bd8285c3ee20c89064e51c0618020cf104ce8234c65162a771b8e8239418823ef70fb885dc42fa20c890fe8832841d6209b1153083a743fb617e70ff38281c1a2e0c5704ab8276c17b60b0706c38271c150e7201076e8d5ec2ee61792b900c267411a609dd1e30829a4453a0cb3072c87f4c1c3239f7057e8f3daf0030e17058b8276c1c760e7b051d8cffac0032a1704925000610423efe9fffc355c11ae09db071d83b6c2ef633ff862085dc41d620e5e96ffc224c1cbd35ff847882a2c12962eb694ffc7d4c1c163beb1e4d4fbfe100208f116d687e0415521fe9183683b2c2fe22c75048583c4415160850947fc5dc4634e1792907fc30041aae08d704ed838ec1db60a570bbd831042ee209b1075885e4a4aff0b0305a985ff41aae09db044b4f9fe133a08d304198d1fc19ae0ed7076e8276c3fb61f97114e4d1fe180208d304198335c15ae0ed704ed82f6c3fb60e7b072b85f6c5102357b0bb889fec2f2535bf84ce8bc9c7d7e274c94dfc7ffc1cbd31bf8ff18823a437f09c106ca4fafe16c60f030ba94dafe1bfa0a34935fcab7c10653abf86bc8a3d4197132bf9b9787dc41cf6097b06bd8276c17b61fdb058387e1c1c2e0cd704fd82a1c1c8e0d6705eb87f1c11ca0a051f1f4d4fe1c8608a311f283a62527f0e4304518a3bc1b693e3f8400888fc14520e29049785ebc18de34a2911fc7ffc6ebe09ff06ff82f7c197e0939067a8234c3ffe206f04cf8eb7c10660c3316078cd246dbe32df04f682acc123e0d7f0bbc8318c3f060b291ed94db7e1b121761170f4eb7e3ffe2adf84128397a65bf08d3051285f1410660cb90559835e271bf099d04698288c14b21f9904d98c4726ebf3ef7047a824e41002315f0572827943f6e088f05af82afc137e27ee98afc7d4c40be0aa306e9833dc149e3c0b04a982e0c10b60a5b06058242c14960a8b07218bdbc13dd205f97cf88a7a7f3f3b9b04514be7e11e21f530642826142fbe269f06c48959c73e6095305d18e5bc17660f1f0bbc82ca41732369f903182dba4d3f08d30576820cc104a179e914fc23c4763e17770fc788ed4713f089b04cd8302c1e160a4b04c585fc458ea350c9d8fc234c4a3e0aed041985ecc42b60d9d10a74947e1b1225670bb0830cc581e3349170fc7ffc3f0608a3064d8282c44560b6b0ff58254c176a0c6306b64e07e19e2099d051182bb41d122b6f188e87e624fdf08d318f782bb43eda0833079f85ecc50160b8307218adbc2edd31ef8478836244ace176106198a38c2fe224ef05c182ecc17460953163a8c3ba49df08a304da8a3be57920c9a9877c296c12160a8b135b4bdbe56de0d890bb08b1d418a12b6f86788234c15da0e89041982964144a09189cb7c267417460e63053182ecc15be0b8305268228c62a2089b04ee8302c177a36909a37c7d4c18360d5b056d8c7c415b9206f8fff827fc1bfe178f05ef832fc1a7232af042d8296c1816090b060d82a6c11460f230fc18234c3ffe2c0f15e0830cc7ac2091e9957c254c1ca60a631e0b4b2be10b60a5b06058242c14960dab163a831927e5f1fe10776836226e5f0cf10fff85d4417a217d1064487f44705e09ff06ff82ebc17be0cbf04cf835fc100a0e6304a98296c12160a9b067a8d0bc127237809a17c24e4485f3afd16074e0be1002334f13a782014719e2dcf1aa782b941bca0f3f19e7c398c479f09531688822325b9f1f5305518268c1b46177f04a98316c14b60a0b0485822ac19d60a9b0bdc822341e1a0aa5045a832d4114538cf85bf8398c12a60a5b048582a6c1a7223b493a7c2e7c1b3e089f1aa74cd3e10020a2906948f40c1d5d354f867a8c93c751e2e4f049c8853e6a8e3c1719834b93e12723a4f05318f36a749f0a9f06318f36a649f09a506d2820141e3e0a0f075b82c7c51021fdb0fe382f9c102e25670472830cc582e17c51047839341bde3c170448836743f062d2d1d9489e243f2225b104f083062751f08f10fa9832141d0a0adf078f8398c6765248f941d85efc3f7e3fdd1bc04823e11e21f53148783c8c11360c0b05258356c15b617f119eb85f4a6a1f) (ReplayFast.packedGroup 6 0x1fff06ff832fcdb1158498fa98fbdc11ea417136c48374c19ee0a4f069c8d7fadf131f530fff82a0c1d0609ff1f7b9bc2411ea0cd505aa8388ccda20a9b07068242c1bd60cacb6c4c20043ffe6e890714824a4125e0baf37848335416aa66d10706834e4195a09eb06058db8add13099d0fff9522417be0aed1f7b9bc2411ea0cd505aa919c4cda209dd070682ef41a720cad04f58f7841bd5548984ce87ffcf8126f09043f82cb41afe1fd104f69c82413ba1755058e820b2de13099d051182bb47dee0c9d2184836243fa266d10baa8277462a24eb10ffa50c2618020cf104ce8288c1e126209070c9d824cda21755075082e8413ba082305ec82494542e08b9077182ecc1d7a1778bb04c832c3e9a72091b658278c149a0bb3063a83a52e4133151057182932c4130a230ff087fd2f8131fff066a82d54cda2082d070687f4413da0cad06c4827ac1bd60c0b04858356c15361f530be9824e4afe20b1cbbf8c225413b957f19945823d44bf947f18600833c411a61fff04d8836c4188235c7076d85f6c618e083304ed87f6c18660e7b04038321c1e4e17e7054b87e5c1bae1f710ba885f4419120f09072f826743ffe0a23064e8a98417da0ecd047a9c9c419aa17f50502919c413ba0be3053482ef476e6093905c18230c11461f99044d8326c1536081906058282c12160d2b0bb58306c1ab608ab06f58296c195a41712eb898dc412be4570b1b8c7d4c15460ea30629575c611e21f53064283a141e3e0e630bdc515c61002697107148db8ad2e30add06318383c163e0f393010505c610021f5307728279416be0abf04df88dcc12e9467184ce8c544146a0b3d069e8edcae4e355b13c38991c4d8e27c71879f82cb41a7d6c71ba38824e4d0e17471875782cb4155d64718bbf82cb414fd7871856f82cb419bd6871bad882f8c76e60b8304518226c19360a9b06058282c121651b1045583b2cd842311105029b6c42f7e0c9f0fb78318c1b520b85043c5b6c6165a2273054f5d6c61bba45b0aad8c31fc165a0b7ea2d8c7d4ca3620c0b044d83c8c1d8637eaa8d8c7d4c18360d5b056e85f4c1586346ea758c250c5a1976b1846985dccb56166b1860082f1c45021fc6ad58c300411a64b310bb8839ec1af609db0fed83b6c18ce0b670fe38205c188208e50512823cc2f9a082d060682d54fe621f6d064e5fcc63ffe5f3184ff837fc16ee178f05d782f7c197e091f043f9acc614722e90a598c300419e21fff04d8836c418820edb18638276c92620e7b0bf383b343ee20c89064e8397a92630c01046999b4413b60e7b05e385dc411ca09b1047999f441881663186008267411a61fff2d70827fc1bfe0b770bc782ebc17be0cbf049c9a444fd2268d12e689d744a7a21fd3068982d4c1aa60b3d04ee8da5c11fa08e5047999f44188209b112dd59f461bb6083b186382f6c1876176707338c032a7a3099d32e094b4416a60d53059e9274413b975d186008355c11ae09db071d83b6c2ef62480a4e8c26743ffe474105a99bd0411fa66d104ed839ec2ee256d186d88397acda30c01076d8319c16ce0c410606826c43f9952d184ce83c4c41fe435104ee573461c2e0d17058b8276c3fb60e3b073d833ec14763a66b468c30043ffe1f7f292899704b6a23fff0fff91d04de820d7f0516821fc16062dff05a956d461802099d0fff9754486a2780104ee50d4616c65a8106a9575461802099d0fff8355c16ae1f57107f8276c17b60c3b10338ce9c1c2e0bd7055387dc42ee20c4104ee8c5443fa20da105b1835fc17660a2d069e828d410fd525186008234c3ffe1fd31fff926441802099d046987ffccb221f710bb885f443fa20d7f0516821fce7220f0305a985d4c2ee60b1304de82394fc821fc706d087f6c194e0a34b9c8c267411a609dd070b8276c178e1f97047285f8c2ee60d52b2c8c234c1af620670fed85dcc61c1499184ce83b74122636971d6f82392fd230c01067887ffc19120e890fb8839ec12f60d7b0bbd8276c17b61fdb071d83b6c3f0e0c6705b38385c14ae0cd705438391c3f8e08d7062082394104240910fbf8eb7ca3c1409184ce8234c3ffe09b12688820cc156609b33c208eafc2ea609dd04cf8fafc117a1ff9043f8396413ea4fc1057753446133a08d30bb9823cc40ce0b53047e820b2d223099d04698290417a21f71073d825ec1af6177b04ed82f6c3fb60e3b063382d9c1c2e0a57066b824ec13f61fc7046b823948fc26fe106c498044156608330bb9823cc40ce0b53047e837341d1a0c0cb008c26742ea647413d7082772dfc31fff0bb082f8415de0df521f051f863ffe1f7f2af0836242ec20be10577833d487c30e43045189c3411360c0b1e7685e42abc308d30fff947842ee60a2517938247c5d22087ea8f0c234c3ffe083304f682acc1afe0d5323a0828b42f2635bf043f5eb86117a22f4ad70c267411a666c1047a97d8417a21f71073d825ec1af6177b04ed82f6c3fb60e3b04f38385c19ae09fb05eb87e9c102e08d725609e302bec308d32f40999843fa6788104898da5c40ee08e50be88289411e61f71073d825ec1af6177b04ed82f6c3fb60e3b058387e1c19ae0c0705438391c1d2e0857040b8959c11ae09191d5f833b4703e3911100759986cb820c330576824e4e7020801047887d4c11a60bbd272097d044bae093123a09bd0419661f633cd0916841dca0de50fdb8223c16be0abf04df94704117e0b0305a987f8cdb420c0b044d83c8c1b8617d305ad8236c14160f0b07758352cab416da184788292c15d655a18bf887fb42e9945a1a29090682f3430c010789826c416a60c4105819a884d84141a1b750829fc16067740b750d1a849d820b0305a98224c1c1d46a1b15094a8419be0b0305a98224c2f3d52a1a1909c282c5430c010bbb88ed41b3e089b054d87fe41816090b20108202c1d960c4104109fb02e1430801047887d4cc6420e6104b0829dc12ee0b0310158b4b416a617d30fc88a43c2fda1fe307928855ac64371c1361050c86180217f53510829dc18fe)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4df9ac3c932e4b9727bb934bc826bc117e09df067f83bd41a720cf13d7c832243ee20e7b06bd8276c3fb60cd70fe39d1e2f5f30cf104ce8234c144675790bfa98de49f7208e505e385f1c3f8e082704ed82f6c3fb60e3b043d87dec160e0d8704f382a1c1d2e0d7b050b8a45c3ee21771064e82ec41e120f1d0fb987f4c5dfa54b9048c8e472c6f308d3066b8b75c13b60bc70bf38fc9aeaf32a77074e823942fce09db066b93ee2d2f30e2d075782b7c1e7e177f069c83bd419e24c79293c832243ee20e7b06bd8276c3fb60cd70fe3996e411c9527992b387f6c1af61f7105e88a20418bd4c798619951e2e8f34fb90472551e63ea6208f05098304c475558798fe887db43ee20e7b06bd8276c3fb609e7040b8b05c4acd4fb9b2dc87dc417a21fd121dc94ee2f7730e770716825dad7730e35061a83cf41b2953b9852f838b418bd43b984698a204104a1fdb041982f9c102e2c16b2dcc33c411a60e7b04bd835ec7dee09db05ed87f6c2fea0b0704f382a1c1d2e0817160b820cc4ace0a25063683a243eda09191c6f93304997254b92e5cc23fc1c5a0b7ea65cc263c1c5a0d8eaa5cd62e41c5a0e1f245c833bab17308ef050f922e6112238a12a6c542e6180208d30fff827fc1bfe0b770bc782ebc17be0cbf0fbf824b41c5a087f06bf87f443ee20e7b04bd835ec13b60bdb0fed83b6c3f0e0c67070b8335c1ace0bd70fe38283411ca0ec5067a998e418820c950fc6827b44d7d56399a888314acc730d390478826743ea608d30fff8a6fc104a0eb10be2820cc123e0c3304f69c8247142084d04ee85fc413c60bbd0674822e440562a170be987f8c1786081d2fd453f663ffe0e4d2e689d8a4983209b106d899364f9b208e507628397c11a64ad905e887dc412f60d7b05ed87f6c13f60d67040b91b64fdb20aed0fb6820cc2ee67f58bf6cc30041b120c9d04e082734199a1f8d3fac51b6611a66c992e0c85dcc10654ad984699dac4d1920833057697722f9b31fc7335887f6c17a20d7b0fb85536658ea60d8b26cc5e9c3f4e09db0fed83b6c3ef60d7b18d387dc2c1b30e4304f09e462feb339030bfa823d49ab20a253b589b1641a725c990520835742eba17770fc782e7418ba23b5068f8eb244f994d5984698288c106668c9057682f443ee20e7b04bd835ec16f609db05ed87f6c18761f8704fd83a5c10ae0bd7040b82a9c19720d89064e82f846aea0ecd23388230c17c60bb2b62cc33c4133a08d30bd987f4c144a76b1069c82f443ee20e7b04bd835ec13b60bdb0fed82c1c18ce0b67049d82a1c1d2e2567048c831b41d1238df1c06933041aaa17d504ee87f041bba0b292e4c9e6641abe7198bcccc23c43ea60c8504c28da7ae333080120cc986661c522afca0ccc2fbc9d320891334c8317a9d331f530be98a7247f4566998fd18310c1146089b064d8302c14160bcb17648336c60c20c18ae4cca0643fdd6c9986788234cd2321fd305129dac417a21f71073d825ec1af609db05ed87f6c160e0a87074b82464fe623ef712b3823d418da0e890fb6833b471be78712ad8991c4df520a3926609d1c4f8e23c9d07478f6343edd7919938687e42b233086304595a46611a61fff04199a32417a21f7104bd835ec17b61fdb04fd87e9cb83209ff06ff82ddc2f1e0baf05ef832fc10fe6ca90596835fab8333ef7057688032983308d3051185dc41cf6097b06bd82dec13b60bdb0fed830ec1db60d3b075d8381c160e0d870fc38351c138e0c6705b38279c1b2e0a5704fd8301c1c8e0a2706b38215c17ae1fc70fd38205c154e08e507629e6a47dee08f536b495ba4106668c9057682f441b1217e1257487fd2add308d30fe9823cc4ace17cd0fb68303295d30c0104ce8234c106668c905768210417a20e9106c48270417c20ec1070c95da43f9a4671051a8303413ba0a4d067e85df413c60bd9045c98002aed3099d05118355413ba08233eb48249415d20df9045c83b8c2ef17d698be283ba417b16d6986008267411a60a230ff185dcc10660c3305768327417da08cd0566919a417a20d890bf0827043fea0a3523388de8a8cd30c010620929a419aa4bc8a534c7d4c8b5278712ad8991c4ef5217d1343482f8c17660b83049c97ea411462b73044d5a1a6133a0edd06c985f14df520a390be197ea66a1e1f52b7d4c287c165a0c1ebbd4c26741b12620929d483b741b2617c5067c836442f4153a984ce8288c13ba0e93065c831a41cf21ff505f1821d4176545a98fe88832af353099d046987ffc13fe0dff05bb85e3c175e0bdf065f9e2a410fe0b2d06bf87f44c55217730419827b4e41209dd07498397ac5531fff365482894d662091eb654c234c106668c904f682904a2520d88bc54d2ca4915276b13464522a611a60bd13f94820b411e60b1cbf94c26743ffe0d5504ee8ab7c11a60833058e85f34181a09ed390452ca611a61fff0ff185dcc10660c332d1482f44c2520c0d3894835541b260cf5104785f141472091eb894c2c7417995129869c9bf82c253099d04f69c824192a09dd06aa99b22ec530cd71ae38276c13627a29873d85dc2b4530c0104ce8288cd7921771073d825ec1af60b7b04ed82f6c3fb60c3b076d8319c16ce09e706b387e9c154e0c4105aa82c74179a0c0d0fe8827b4e41209dd0fbe828d41c6a0d1504065af263ffe56d0a5e4c2bb48d925dc90bb8825ec5ee675c8aee4c3004136209cd3da05d7261802099d073d825ec16f63ef704ed82f6c187617f5076d8289c154e0c4105aa919c413ba0d953364c7df4146946c98fff838343fa20cad0fb882fac12f60d7b078582f6c3fb6095b06b38205c193a08cd042682e8c140a0c52b464c300411a61fff23f885dc41cf6097b06bd82dec13b60bdb0fed830ec1db60d3b05838361c3f0e0d4704e383a9c16ce09e7044b8365c19ae09fb07238289c174e0d67042b82f5c3f4e081705538325c1882083306199be24c8920aed37848327419aa0b5505f699b441c1a1fd106568362413d60deb0bb08302c1216176b06ad96122c893) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17c31c9e8ff741e45733586788234c1cf6097b06bd82dec13b60bdb0fed830ec1db60ebb0fbd82fec1c0e0b0706c387e1c1a8e0927063382d9c1c2e0d97052b8335c3fae093b045d85eec180e0a8707238331c1ace08e7078b83a5c10ae1fc7040b82a9c10120b89376a828341a7247d51b9b82394756e0c250636826cc12325ba52aea9e9541be64cc0a3eac361414ca6dd53a8a83274541e0bed11e582314cf0a55d53d2a5b756a12a729532ea957561be66c04b2eac200411e27a5506b082fc42eee0df32bb298054196e48152c8a8eb8addab0c01046982ac4123a0c9d30aa9ea542eda247d04198d31cb6aa355d0620830c4192a48d5153583044128a0d99346a943548eaa2596b46ac2a4c7a2d48d59b0883554146950d584ce8234c13ba2a6b0fd4836642f320dbd0fea820b48eab0ee906b983762b6ab0c0104ce824641322084116b382d5410220c93054982f3413ba0cb9074682634151a0a35045e834f416f20c5905625855611a60c0d17cb9d4541bda0bcd047287f4c1aaa46558fe28364af4ab0a0d069c9a654f8aa7255861288f2c11ca4255ba8a83272f8ab08f10fa98234c1232729529ca8dcdc11ca3ab70fe2831b413665ba53dca9dc541b4a0ba5065295e54130a576505b755e561ade0bef044898362f72b1f5304c183bbc1be609e1149f54e563ea60a653a8a83274541e0bed068e82d1411722a5d3fc29dc54100a0b1eb4cac23c43ea65095394a9ea541b0a0a65354a826142fbe52e506f982014aeca6c64bd4acdcdc2eda3ab6b54ac361414ca5294b94ac37ccb9315295847887d4c912a0a8307418347c1a4638a104488266c2fe22c75078583b846eb94895bb8a82e94aa2950958469830944796355d0472832741b667b14bb8add1941b0a0a65297292c52f62b0c010620830c4e2294b1586f995454ea2a0c9d150788f2c186608c505a29a692ea2b2e2704695545611a66515b00a9205410665915950785ecc18da4614b88ac3254189a4e1506f18251414f20c110fe053856133a0edd059e9985611aa0a34a30ac2674a82a0c4304518226c19360c0b05058336c11660ba3144983134177a77f0aa0ac7d4c2fa60d5b10158302c1136302aa40ac234c1d660db30426580561802099d0469828c4186208b90620822c4c3ca0ac50fe9830cc1d660db3152e832742f1a0bed11e58225413ba0bbd2cf287d4c405617d306e282fbab3cb1f53101585f4c4ee6290f10ab5879618020a2304628eb8c73462a0f068e82a441d420aa106c6828d415f2361105c98885aa5cb0c01047887d4c150a098504ef837cc73e67265056f95d9416de3ae333b28347418620c4104588232414220a911b8685fbc63620f22abb2c27846a7d6765860082514118a3ae3068e9f594192a516506208d57412317d65860082674189a0ba306f18314c1dba0b3d0ff1828d42f3e08d506d08f45aa2cb0a23064a8225410220b430534831629ccb0e5304a987f8c1426179f1b05832c416de09451e8b5c9961c5a0e5304a98284c1cc6360b3632c3c7c128a0b6eba32c33c411a6373704728eadc18660ec50fe287d2448fa0c250559826cc197209192dd285e7ccb4a54b906bc837cca7495ba586008e37c10b20ec1040854e9611e22c0f14718e93c2fe232af0bc28b2baeb4b38df104e82042cb4b0df32f5288274106269a5aa5c962e4e34b2c0f10058cd24749e084310da57a9610220e311c6f825e4a9720c6906ee8b03af54b0cf10ff8830241be641c4b952c5fd4814a0e17048b8345c162e09db05ed87f6c1c760e7b05e387d9c2fce0de7067d828ec3ee22ea70bb850296ec4a0e7b04bd835ec16f6177b17938276c17b61fdb061d838ec13ce0cd704fd8289c3f8e081705538235c8a4a08e525e282f44e249452586788234c13120cc51eba83272e24b0cf104698322411120c9d12b382dcca5a22c16bb12c33c4133a1f710bb882f4419121fd1044497a0413ba0b0332128276c184e0f2706ab836546d7e0b52b212c300411a60edb0fbd8279c634e0c4104d083684ef8a0c9d078e87dcc16e6257ebbe2c7f9c102e0bdb0fed8289c194e0d95051a52f161802099d0469829942ee608331f5f827748e820dfd058185d8c15660a3510df83622d38b7ec10bf482da43fd20ea9056e5071619e208d324028361414ca088904c4835141e8a0cc505448c43c3ee20e7b04bd835ec16f6177b04ed82f6c3fb60c3b071d83aec1b0e0ea706338385c19ae0ba706b38215c3f4e081705538235c106617b32382833541a720ef5046987ffcfc8a7c4505ef97514193a0b731793575163ffe092f05af82f7c2fbe0f1f111182014141a09df2c428e7cc15be0e6307168254afc8b08d30fff837fc13de0b9f111183274141a0cff05b98bc9c1c8658850bbf820141c5a3c0abe22c7d4c11a64585111183274141a0bed05b987dcc8a0a2f272e4c99e14b10a6c0527c29fe161506098311c08347a9f0b5785265c952e2af0b738526c259e16100208f105b0832dc156e0e4311c05ce161b1e080f06078283c4456234d04028abca9b0b720506f7922e412dd658591158caba8b0b1fff04ff85e3c175e0cbf05778267c3ffe0d3511159c214100a32af3a4283934d90a0cad0fa98390c1146089b064d8302c14160d5b066d8e35c2fa56c8584f58b0ac1bd574858fff828343efe0e2d06bf962163f1a084d044a8378ae10b099d05118bc9c122609dd1b9083c0c2ea609bd053a82034126947058fff9e41444460b770bc782f7c15de087f071c827d43ffe5f310478914141986389f07915141643960c00bc82c7ffc940a09ff06ff82ebc17be0cbf0fbf82bbc133e087f071c827d4125a080510ad8367444760a43160752816b00a3876b902ce7cc100a32aeb102c7e3c1d1e0a0f0402894ead80b0801051498662e80b09af0fdf8277c19fe0d8f141d5601614460b350ffa52016657e663127ec942e49bf243f90fe887db43ee2211d073d825ec13b60bdb0633827ec144e0d67042b82834419543f9b6fc87efc165a097eb6fcc24b47e39) (ReplayFast.packedGroup 6 0xa0b05c18b9d2a6bb0e2f04af82004f2ba09b714878a7fc578e0b690fc05957611a60ded12115e576100209b7058f882b45a5a1f8106888214458ea094b18368242c1d520e1b056e5997619e2099d04699d334b65a0d1938b691c744b16709d3d4e820c41272469d04ed82eec148e0bc70bf3823941a920a250404823ec19f60efb05ed87f6c1c760de704238345c13ae5cb504198327418660ab306368a844165217a904ee82ef41be60a0504af87e7c2f3e080128ce838a4135e0eaf07168d28aa33b0c5f334e89dccad3a2e0707298318c66923d10ab4ec38b414bd669d91d587d4a8d3b365706785ea7618020cf10469980741a9208b11b9b8eadc11ca09b305e385f1c13b60bdb076d822ec2f760c4111c5837041cb1709d8678832c42f8a2e88a04ec200415ca0de5045f83cfc113e0e63071688f3a8e3b0d85053282514118a09390400833c4133a08d305029cab4f2da701d06588bb9c10121fdb0fbd823ec1a2e09db05ed97bb41bce0bed078e82dcc79c60e690fb4827741bba0df3260e9e0741dca0de5045f83cfc113e0e6307168254c6d6a0b4ca60ec2dfc476a0d9f2e5c8398c6611781d95e383b0c15ba3ab5060d5c076c03a0df32df65807618020cf1040487dec11f609db05ed82eec18f60e31042082ec2b7db0cf104ce8234c17120b49045882524bdda09db07038361c1c2e0cd70feb820cc2f664fad066187f0c13ba0ddd3f7683cfca9597eed8fcf93bb2bddb1f670bf3909529ddb17b3257685ddc12ee0eb73ddc888ac742e2db2a576c23c43ea6776d064e8a83c2fce1fdb04ed8341c1b0e1fd727d68330c1e46089b064d8302c14160a4b06ad8336c12be17f10be9839b48ad9776d8fa9831b4ea2a1f6704ed8381c1b0e1fd727d68330c1e46089b064d8302c14160d5b066d8257c2fa6456d8fd18a362f2db09df056f837cc1c5a3a8eb8b6c300419e208d30706828c4186247ad05a483524196208b104a49ea547f163f5d062083614118a1fdb06ed828ec10661787061b82f6c1c7617b3048382c5c140a0939395685e7c133a4fad066187f0c13ba0ddd3a5653eb6133a1fd9067982ff41dd147ad8600833c4133a08d3040487dec11f60cfb077d8276c17b61fdb071d82f1c2fce0b8706f385f6c1a2e288104eb83104f65a08e5177e83614118a0cc30502820cc2f661fc304ee83774e55a09390bcf9d2b2e55b08010514838a41a520a2f1209836e47dfa0acaba56c7e7ca95b0df307918226c15360c0b04858306c1ab60deb052d8257c15ba1f530fff8fc2c2fa60cad050996ad418a57b2db4968234ab65b0cf104699c4b48e9a7a95040487dec11f60efb04ed82f6c1c760bc70bf38379c13ae08e53496c2894b96a33bcb896c33c4133a08d305119ff3416920d4904a4910b49e9a0c9d0bf387f9c13b60bdb076d82c1c1b0e0d970663899f41c3209d9056285f6413fa1fd30411510b6133a08d30511823946e6e0bc70fe98276c160e23f2bfe6c300419e2099d04698288c10121f7b047d833ec15f60efb04ed82f6c3fb60c3b071d82eec100e0a4705e387d9c2fce09bb063d82e1c1b8e0de705cb8211c110e09d7070c90b3411ca17c50512972d417620833064e82104194239f705598a84410460edd063450b3611a60a653a8a914145eea0c9cba66c7d4c1a7272952aea9e5d41b0a0a6524a692ad48e9a50b506f9957d41b065765077753d36daea7515133e8dc043ecd474d8469828c4869a3f8b3ca687f6c1b660ac7056250d3619e208090fbd823ec13b60bdb046385f9c1bce5cf4bca6c33c4169236bb1fc55253619e209450462992341862404d2b26820247f161fdb1507559361802099d0fbd833ec15f609db0fed830ec1e760807064383c9c12ce0a970fcb85f6c14ce088706208283412320da128b2828d42f1a0b3d06f15013618020cf10469822741b1a718d040487dec11f60cfb077d8276c17b61fdb071d83c9c172e0e57041b85f6c510209d70620820cc1b425c8d051a833cc6c220b92b8c6c3004133a0cb104588fe2c18821fdb076d8376c2f2e0c371d718276c17b60f27072b9723419e60b9306fe8d84414695c8d84ce8288c18463611077e828d2c91b0c0106788267414464d0d3a8a87d9c11ce0ce705738276c17b61fdb061d87dec160e0927045387eec1576098704cb8202412320e3111c5822c41b820bc139065343618020cf104ce8288cf81a0b4904588a83c193a1fdb0bf387f9c2fb60b2706538276c17b60c41058382a1c1d2e0ac106e082f041232720d862c82d0c1dba0d3d330a5f03618020cf104ce8234c1446080911eb87dec11f60cfb057d8276c17b61fdb061d82eec190e17e7054b831ec120e0b4704238221c1c620c9d045c8246410820ac106e082dcc17620c59077c82d0c1dba0ae8aafac33c411a664f5040487dec11f60cfb04ed82f6c3fb608c70fb385f9c1bce5cf52c5c952e4ea2a0c9d078e85ecc3fa60ac5198090bd41b4a5794a17ac856c79ba302aae7ac234c14620ac50fe985db4741964f5867882d2481ea3f8b051887f6c158e081711de82b1281eb58b92a5c9add44cfa0b45076d85f6c13b61fdb0fb39d454541d6b75b6ba832743fce0bdb066382b1418660a0538d25b5d611a60db33a8a82b141dce0e3b07635e5d619e208d312c5961d411ca2df905e385f1c3f8e09db05ed87f6c3ef60b070fc3822ec2f760c07074b82024522e09191b9b8eadcf52a0cb9061982acc18da75a5285a9ee54956a70b4ac3ac33c411a60d49040487dec11f60afb077d8276c17b60c3b071d83cec17760807052387d9c2fce0a9706e38379c110e09d7048c972d4193a0c6d3ad29ee54956a6ab50bb6828c4106629d50bd9837ccdd6a54150fc28311412dd6eb5aa0a8310c11460c9b05058336c11665ab5843182c7ad56b50b5365a52ad611e21f5306428261416de0df32bb2572d6414e08d2b65ac234c18da0ded05599d6943fa60c333dca824943ef270b5850299692a16b080104788398412c20d6105f885ddc1cee0ab704bb9eee41be6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f6d2f715404ef3c657e2b009d678c1be65fe2bff1cf6b42fd15fe3b6f183bd455d6222b1b8855f8e19e231ed17369078c3ee217710fed833ec102e2a61054e8322416920808b6f1c33d45c0d4de3867a8a11aebc70865167a8356c749224f2bcf1d278c180159e3870a837cca3c549e38fd082184188151e386319bb8c12a541e3868b85d5cadc55ee39d3082022ddc72d111ada53b8e3f020b69056e55b8e133a52e311e385d4c1c6a093506fe826f413b952e3976682672c5c709dd05b1820caf9c70bc907385738e11a6340f06f687f4c156644e2b271cc7ac1ba944e3a3a085e4af1c775fd077a9a38e1be6404307069158cdec6092f066f9958c13bd6f6384009758c14520e290494834a4166e0bf70bd7831bc155e09af04968d28c134a3ca2aeb1d470ceac6093927315d58e1a7e092d045f5958e125a51c2a2b1c33c4618e71c3073d835ec13b61fdb0fbd87e9c102e2ee12031820229cc70cf105029318c10121f7b067d8276c3fb60e7b0bed87dc4e3860c3114408217c125a0a5ea631c2e247f161fdb056387e9c102e2ee139119ea541b0a0a653fd19018e123a2bcabfd1da70cf38669a31d7182514118a17b31507831b4974653a3064f52e8e125a0e9f29d1d768cc74708a307918310c521d5da38fa98226c19360c0b05058356c19b617d3062196462d34708f10fa993c8c125a0cef04bb8363c1c8608a3044d8326c15360c0b05058242c14960bcb06ad828ac16d617f106f083a6413320a190be19828c158a0e9f061985db41b5217d3064e8371417da346eb051c20048c860c6d05da8230453214f238400823c41d1e0a770fb787efc1c8608a3044d8326c18160a0b052582f2c1ab60a2b0bd582dac2fe20de1074c8266414327e232321831b4176a08c1071e82452fc471f5305628327c1866176d06d485f4c193a29c906e28304c17da2156b911c3004133a08d305b69190cf29a3ab71507832742ee20a650fe9823141d66091d073d825ecd38609db05ed83b6c3f0e0d4706338385c14ae0d67045c828342f1a2a5d240a82f04152a0c4104ee82084177a09b7052f824b414fe0e8f211087dbaf3870a7f0496833fad3870c7f0496823fae387278106005470e11e21f532d2182814127262c3236183214130a17df3fa151b0ed5861f8f141d831fad58769432ca183a3ccb0a0c9eb161c20043ea60ae5077282d7c157e0d3f056a8c7ac10d60a6b07358302c12160d0b06ad82a6c1cb62622bfa1d2ad4166a0cf129a1820243ef60cfb04ed87f6c1cf61f7106188a2042f3d53439fc59ea543fb60a6504a28eb8c73e64e653a0282ac4d1aa179ebca1d72d411c95943b1028a0ead2870cf1051887dc41cf60d7b04ed87f6c3ef61fa71770820248c860b6d36605190e541e0b451d5b5690e3ea61f5d055183a8c19ee0a4f053f8214c10b60e5b06058342c101609cb073582814100209392421cb99c2fd21f8105908375280871f533dfe9ce0c15460ea3053f85dfcc8e20853072d8342c1cd60be505ea5ce0e10020a053ac1828a41c52092f0bd79d1c469457583849c820043ea64d03264190fe4a5060ae5077282afc1a7e0f3f045f82b547fba086b07358228c18160d0b06ad8396c12a60e5305198968aa5077405141d85efc18fe3fdd1247890ba990708010600833c4da0609db073d87dc42ee217510558836c413620809067d87f6c2fb60c4104189cc0c15ca0de5069f83cfc113e0b2d19e75cc0e8606085f05968317a8607283b064f831fccb096d03b081833c29a070cf105af85f7c19be7871056f9f00cbc061771073d8276cc2071f7b05fd9500c10115e038600833c4156209b1040487dec19f609db0fed839ec2fb61f71062085d4410623a8ebe01dd01473e60be507298284c60a154038600826741562091d0bb88be5c1cf609db04938319c16ce0a57060682f341bfa67fd075087d52cffb08c9131091952f7fb080104788360417020df10fc78293c1d1e098f0596828141272253abafec200411e20cd534de8360417020df10fc78293c1be65fbd077a94df41a72222b237e9a2f42fea6afd070751bf61b1e4cb91b038394ad5fb0cf12e689d8a41b621771073d825ec1af60b7b04ed82f6c3fb60c3b076d83aec3ef60bfb070382c1c1b0e1f87063382d9c14ae1fd7045d82a1c1c8e0cc7047383c5c3f8e081705539bb541011537dbb5e85fd41a72657d0fed835ec3ee20c3114408383acafb0cf1065d836ec19f61ffb078383a1c2f0e0ac70fe38339c102e1797076b830dc10127a9506c2829941c1e08d3065885dc41cf6097b05bd8276c17b60c3b076d8381c3f0e0d47063382d9c1c2e0a5707238359c1e2e0aa7376a82834ca295fbd86788234c134a0da51183820143fb60a0f0707833ec3ff61fc7076b8bb84101208f5065887f1411ca094505a28203c106660d9068e8985ad37b1f53239e823741ba60cf7052e837cc1dea0d39050292af2ed7b2ee10fed85f6c1af60ca70fb891f742ee14abdb1b88216c14b60e5b06058242c1a160a4b0fa582a2c153609cb163a83c8c2f86573cb45ec30045dc235e30fed829ec1af60b27065387dc42ee2773da2ee89feaae7b17e9143685da28e7b0c0106788267411a65edd177087f6c2fb61fbb053d835ec1c4e0b2706538345c3ee2177123ee9b7748bba28810620838c4104208b104d88368419420809071a830d411f60afb077d8b0441e7a0bdb061d838ec14ca094505a282774170e088704eb8b94410660bbd049c957542f660ef506f987e7ca16a0a050bcf8257c42b6569d2110823baafbb0f231d648d1ba8fbb0c010678830c47f160c410404836843ef60c3504ed836346ee56ddda2ee83004133a0c4106d09aee28bbb0c01042082f04713a0c35046a82ac41b6231a71a098b872bdbb0c010678823d42fea73350fb885dc42ea20931332e82ac4ec5209b106d8820243ef60cfb04ed87f6c190e1f670bf385f6c18820a41061882b041b8208310502824e4caba0c3306f995d743f3e535cabaec2b7c956a5d710462822ac1cb2) (ReplayFast.packedGroup 6 0xf052bf15a8aef54a75fca515c302c1ab62cf4a915d572c174a1ff930158367440c2088b054589c341816090b041e85e0c3e960ecb05f48b1cc2ed1602b8fa98818411160c8b05458262c4e1a0c0b05058242c1e160c1b06ad85d2c1d96099b056e83c8c15860a7d0be982fa414860ba8aae5d9b2c59ea0d5b05ad85d6c18160a0b04858332c1ad61f6b070d85fa43fd256cb25a582b72ad97083d226559b2e40c246cb844582a2c13160c0b048583c2c18360ecb04cd8d5b2f9970ccb07658302c12160c1b054d9ee2c15b944cb871e826d2f1970ccb161583b2ad19740cb04518df2415360e3d1b945032e3fba083d1a8482f52de97574b063e829f47ec1574b87918c7ac15360dd50485835f47c214b4b86be829f416e9534bb7258228c1e460a432aa587d4c3ffe0bdf3ca55552e3ea6594b05db9e52ef71637eaaca5d8e2cec965e4b07218228c1536090b052d98dc2bc9727753725c226cbe162890bb25c200411e20df1052782204e8960c1b050d88d3418160a0b06658226c119617e93dc585da2e897550b056e9ee2c11360a9b06058242c17960d5b0765828643fd20f2907078283c120a678b062295d92cf1724410bd9995caf7171f53045183c8c14860a7d056188432c717080104788332410526e8b072882544149e09f70fd885e2c3f16084b06058242c1a160c1b054d8272cffc60adcb745c7d4c625a6a8b29458374c2f9e08ad1cee89dd2d5170c1b06058226c4ee9528b856e97c2c11460f2305219b22e11e21f53056e82b0c14fa17e9066583b2c1816090b06ad836ac2fa60c85054283192be170801044d82a6c1816090b040583b2c2fd21fe905b48f9329617084306548a782a6170801060d8246c18160f0b0665821ac16164842aa85caf0415ba0f2306b48cf1ab217740b04045a42e16a6610b0ba95c42e16a66e0b0ba95842e133a08d3068983c4cc5c56e0b84ce8234c11c6176304ee8244c10657a0b844d82a6c1816090b060d83b2cd389620b87a28239284170c0b05e582862b81717a514988d8341e45740b9f918234aa8170d57046b8276c1c760edb0fbd85dec74cd700bbb148d802a01766b306128eb8a80170b453bf95ffce14967d7306059bd4a9fe70dc333a05dfce133a08d32e689d8a454ae08330bb887d8c1cf6097b0bbd8276c17b60e3b0fc38391c11ae0cb90ba991d0445ba0978acf9c200411e20ee504f28223c1b860f23044d8302c1496176b0bf88307412e966f38bfa95f8a8de758f30fb85ebce13c20e4312775abce6c020cd7076b8275cec5209db0fed838ec1cf617db077d87dc4b1e668f30ba890272b1e7211706785a3ce19e23f8b0fe882022a1e7098b169683c2c1586099b07915bdce2ed20c0b0fa55ddce100217e933b9cbd742ed14773ba0987f6c1af61757210952dce10020e2904948e18ac6e70a290714837a2fae70a4b04a58302c1216089b070d8952acae70801047887d4c1b020b8107288254416a217f704809d9cc18e61fb3043995f72ece725fd044d8326c1536099b06058282c12160f0b05758306c15b6174b05b582e6c3f160ecb052d8262c15ba0ac33839827dc90e70bc90fd85c1ce55d60e0f2b598283cfd660db120d98263cc7661fdb042383d1c117217e906b4839a4181e17c5057c58ece19e208d3067d837ec102e0ed7041985db4193a0bed048e825cc10120f250fe88888c4d6a0d88a0d9c398c18a57eb3a7598363abd670d7b06539984a9d6717ed072a85d32ad670ab9295959ace19e208d3067d8205c1dae08091f3a83272a5670c5306b183434121a1fe905d48390c13c20bb4aa59c33c460ea2a61048e82bb4101168b38fa98234c1b3a0ddd049c837cc8da60a0f07078cc043fb61fc7040b83b5c2fae6bd30bd98334c10660b452099897f411360a9b06058242c3e960ecb052d9a34c18a60bc306e28318cbf52098f05f688ef28267099d0fa987f8c3f660c1307918363c15365cd106d88242c13ba177106f5839ec12f609db05ed8319c16ce0e4705138359ce066098f060682cb43f9a0d5507475c0ce18021fff0706828c4e826176d04f1832b4149a0bb30bbc833542f8217b5074a5af4ed3a63781044d82a6c1816090b0fa585dac2f360ecb07099a34c1a9a094d044885f0c3ee969d38fa997b4c608208a30be985f74ac720d5aaf69c226c15360c0b04858a24c14b60c52a369c3aa4c9a60a6336c987ee4181608ab0fa58356c1416244105658326c48263f810bb45934e60821f85064d8fbf4bea568d3860785da42f8a0de906548203c16722c02afa9ddd4c1b716f53844d8de029ea709392ba95dd4e147a17b8aba9dd54c13ee7a5325a987d94f7263546a5a9d194cbaa60add060d8302c2f165a52aea9c30141d8639b507915d54ea2a65553a329837cc140a3fbb1e91888ac1ca6097d0bf45454e6c020cd7076b8275c13b61fdb071d839ec1df6291707075194e1b3a4a52bd29c2e94ebc55a5384388369414e14a53b129823d4140a6e92b129c37cc3ea60a051e918856c19a6253b0fa987e0c521e222b04518394c12a6089b04398d81c147a0c0b120987d2c3f56176b0bb48255411221f74bdc9c27dc180a0a711f288de02e72717e51fe454e4e18020cf1179388f1c504e6992b6c9c3cac1136344d0fdc5564e674e0c0106788d5ec40ce69938fed85dc43ee20cfb0fe8830c4101208b106205ba4ec026098f32899ec4ce8261fdb0bed835ec194e0df32a499378cd9260b05050783aa474256c9384fb8a2cc1d523c52aa49dbc4c13ee0a710bc58212c18960c0b068583c2c183609cb04ad8d92415b96f13b30983a3c15ea2e0719a48d86c6f917b138664820a413ee75e3127985e2c18960c0b07858d74c1836095b056e828f412a5651386ce9c44c199208293af18a6cc49e5711386f99d04c3fb617db06bd8329c9bc65c13350983a3ccc2779e30fb885dc43fa247dcb509c2bd47a4617e9053e835f4c9c542138fb887f444c955c1384fb8a6cc14e14c13a97185d4ae8270cf10469833ec102e0ed7153082a742eda)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe5b377d8302c1a161f81060d8272c1cd6457ab77dc216c1cb60c0b06858306c13964f7b056e56beee5f60b0b15f88ad32e5f7080b05858302c1e16089b042d8246c1ca60953100985f746ae144fb84789ebac6ba60ccb04e58334418160d0b1d26503eeba560af5053b57dee12b63390b7bdc27d492d54f7b85b485fa2eef70a4b0fc583b2ccf75477b867a98e8af6f70d49040456dee1da22ac92ebd8254c18c61fa3056e8f5cc4e915d7b860d8386c1816090b0bc58252c5691457b8400896d43fd217e9056e823041afa09d4b0bdc27d4f9d5417b857a8a31afcf70c411b8082ceadcf70af51115539ee15ea5d2abb3dc7d4ce8f64cdb04a98a78c10c617d3103985d6c11b60c0b048583c2c2f160e0b06a5976aae8f7085b04ad8ae8c18160f0b05648202c189638f2b83dc27d41d1d507b844d82a6c1816090b2fddc306c1d9628cca7ddc292c131657bb963a9406acf7729313bf551eee3ea6085b052d9aeee1816090b060d8356c1536572b07915f6ee11a61771183a839ec1af60e1d04ed87f6c10661f7b2a595a6ee1a0a179ea4ddc202c16160c0b07858332c1136091b155687fa29d770eab06d58302c1216080b0fc583b2cefd56abbbb9e8300295772c753bb95caee1496094b06a58302c12160f0b044d8386c11b6294aaa5dc306c1ab6314aa25dc37cca17578bb84008ec047ace0941051087e02a1770a053f9d8b1d4b2757f3b85258252c1a960c0b048583c2c1996089b070d8236c96756b3b85418a4b296772cf507918228c62da306ca19dc252cf27638a0ae9dc226c13360c0b07858292c13162c75386d5e4ee52a22cf2ac9dc2004ffb620ed3f6d8314410a2743b078883444b5b63b4d291d83b0c62960add16d682a6c3f02090b0765896d2a477080107918f26c15361f810485825044e51743b86ad82d6c2eb60c0b05058242c16960ccb04658382c1c363b4d27f55ff6ea7b62cf506ad85d6c11b60c0b048583c2c11160e0b06a583144e3b60850a9edd1b2c18a2085126ed8ed349616528aa6edc386c1236090b07858252c161671daacedc20042fd20a213f605c76e100208f105708238471d97edb8428823c4428209112d6d8ed34459a2419172085fc2b5b7080104788386c1236090b07858252c161617f1172087e0299b70c1b070d8246c1816090b078585e2c12960b0b2ed55c36e18a2085105708238479d97f5ba7ad82002beb70e1d048e9642a9eb70ae50772827941602645aa3adc23c43ea6529b34ad967cc1b860f23044d83a6c13360c0b068583c2c2ed60bab04c5825d418a20e7311d65a56e3ea617d306ad8302c111623a106285f96e159e0d0535155b96e160a46f2a72dd546cb9360a4b06058222c11360c51077099c6a94b77c9b163a8292c1c960c0b0505835ac3ed64a9b0bb782ce4bb35645b848199e6a88b77b9b3e4d5e16e1daa086b0635829ac12d60c0b05058242c1e161f4b0ba582a6c1b966b9b045159e6ef93608653dcdc3724db362c74b5cdc9ac4cd360a43307585da42fd1439b8678833ecfa555d9ba40d87fbadb370a4b06a58302c1e16089b046d99c6af337499b240d5666e1c06699bb515944aa93371f530bb587dac18160a0b044d82d6ccc556e9b87028380cc585769b868189f2448d9669b8fa98340c48da086b15b98c7aa95370e4304f0826d2a5370f11042889834d6557c9b85029e26ab93708f106ad8236c18160f0b04458352cc835789baa8d8292c1a960c0b07858222c16960ccb044d8216c11b60c51167a82784b635671b8fa98228cb3e62904ad8dc7d4c12061fe9045183c8c17520c430be98b98c3f660eb906295d46ee8162ee0aa8dc23c4c83608f10fa98222c19160e8b06058282c1a16176b06ad82dac17562cf5290d85fc41dc20eb50584825b418ca17d30739905c2a43708f10fa983c44d6560d75062183924156a0f3306325906e10a20c51077089bd2b037082917169404a903708910be182dd2a037080104788214418a20ce107708e3b29fd76deb0ff45dfae2fd241eb0ff459fae1ad217c3194082b72b7d70edb0bed828ec13b61fdb071d8355c1dae0b173cf55b7ae10020c5134e29ddcc12820d9d05d45e7aea5c628270ba99b82cc21645aaa8f5c5fa4edd61fe8a0f5c20041ce20971049082d043f0176eb840091bac5eba1f80a375d11ac10017aebb1b982002b5d7092f05af925aa95d708010514838a44826093922b55f3ae10027f6b057283b9416be0bd504358302c1ab62cf5049c87d4c5d6a229b18f5583ae3ff217693cb55fdae1002496b0514838a4125e7b6aabb5c37cc1272456b05f45edaec6d61fa5167a8356c18160ccb05f458dae3ea6093905f4975ae19960ecb06058242c1ab60a9b3315515ae140a3d22bcb5c2ea417d1596b873d83becfb55496b849c823c4dcd60df12f3582e94f9555e6bb9c9881eadcd773ab040082e9410ca406b298582b74f0d6086b0535825ac1816090b07858202c15160dcb0bf487fa416d21f812235c250418a1786b840082f541baa1fe5052a835f4575a1f80a035c5f941002739305ea8219410d60a6b06058242c10160a8b35d5c3144589a0850b9d5de2ac10d631f3053550eae55ea3600bed5c2eb4f4555dab8738825c4100208f1046882b445de145ab8678833ec1e0e17870fe38339c17ce08170bcb91aaced560809061288f2aed570cf10ff883d14f28546ab84699402c193a1fd305129882c1bd952ab8fd387fd4e82542ab8ff1833caf9570df334659bd2c5c0d4cab8fc085da411820be8b255ca7fc2f062b9abc55c200417aa0dd50bf287f948e5550ab95cd8310c3ea60e0b10568f26c12160ac31f2d55cae11461f832f1551cae3f2a5b2abd95dea94f1c55b2b8bca8ba02d6571f530bb58356c2fa60c1d06e185dd2fa572a0f0404574ae100208f10740826041cc2096106b082d8417e20e010780824e4a455512bbd529a38ac257090b054d98e8afc571f532f15c2b7415862904a715c310ca1e617d2ab15da8ac126d662b845188a6c1e457a2bb47987dc2b457) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xccb07958226c2fd21fe91b7983c8c11460a1b066183b0c3f060a0b046587dac2ed20a01059082884175217910bcf83cd41a0a17c506ba82fb4e9ae79e33d959ea94e50e1fdb06bd9e49c3ee20ba30ba885ee2e9af0ddb0bed82f6c3fb60837280590aac5b6548d7b7ab8302c1116089b04288dbcc1a2222acb7abc202c183678a712148dbcaceaf715739cb96a9cb6af08010428834441e225adb2cab8302c11360f2318a583b0c11b60add0785992ac1a964656acabc200410160a4b232b5c55e100209f304328b3d453fe0d5b046d8302c1e16088b06a59c79a8caf45c70fc05e95ea1566c5704328b3d41ab608db060583c2c11160d4b280d5b15e3ea645a7163a8292c1a967ff3060583c2c113608db19c55c15e1c860a98a82bc200411e20e5104a88354416a20df1048082204aaa567978bf78a424b4cd7b97849c9ea5ced2e0a052ecb5ce5e1116098b060583c2c133640a6aecbc23c4eb2e0df123fd5d65e1be66497225d9fa5c19be79e30bed92ad43fb66f172a1382ce42fdd7e97a9859f69cd19679fb3a4b5da5e3ea60a83074182f4cf22d7a97a24b85fe41a0a095f0400823c4c92e0e5104a88354416a20df121fd5d25e15ba692707295925ed37644baa24bdd45c121e17df3993968acd4564ab5059c837cc2fde0a05378bdda1c11460f230fc18af0418365dfb06058338411160ccb0bc882d642fd14317875599a1c1b555d17840285e7c66020f1eba8bc7d4c822e0a8307419e45e3f1e0d23044d8266c18160f0b040593eea822f66173b0b837cc8b4e4e17bf9d8b1d2ec2f0da505d29169acc2f0801280b823c2f42f0cf1076d8dc745f5209db05a49e8a2c42f1f53054183a0c3f1e0d23044d82a6c13360c0b048583c2c14960a6b04c58fe6c17a950178728825441aa20b51233357f9e1be635aab7f3c323cf3c60e8ebbf3c32c43f8a0af8b3f3c7d4c15460ea304d18374c149e179d0569834e4fdce0da505d283bd410a675e7842d8296c1816090b040595e1ab3cf080105458252ce3cf0851068887e046a1a45c6bf73dcd9ca6ce0ef5040087ffcc1ce0865163a8372414960c0b044582d2c19960d6b047585fac11361fe9045183c8c1c860ba905a0823041282088d0bc8835b41cea2d46b073df59c10021fe90bf499d9c3f020a212db382142cecf080104a083144b6cf0a8b04858296c14a57367a2b394d9e10160c0b042d8294afacf0ccb27c383b2adacf0c0106208a2041d6208a1057c5159e14a6085b052d8396c1816090b06858292c151609cb163a9676c1dea0850bb33d7c9c9a4d5667b293823d4e4cd46678480822049ea55a678bf78dc3411220cd8b933c24e4100208f12c338394412a20df10fc78293c13ee7a532d29984ac3f1558678fa997e9c974e0dd30be782f24180a6fc6bfd3d1e1c4ee95fa78fa982a0c1d060dcf069182f2411360c0b040583014b14d4ba7bb5383694180a08cf31539aa9afb4f080b05858302c1e16086b044d8246c7f3d45a78fa9942acdd4e0c0b04458226ca03608a306a59ffcc18862a70b753c292c1ab66c46bb53d929c119e62a7355382194b54f72bb163a5aa9e3ea65c9b3c538b3d4e88d62a784058382c16163c9b06058242c1e16089b12cd5929e17925f273f935e29ed7560800ac53c2a6c1336090b078587e2c13166b26a053d52ec1e457f27a69394c9abe4f0eab06d582eac1816090b06858202c3f160e8b3593c39c48c4e0970b993d6bac19bd5327aa238302c10160a4b06ad8b3d4d88d4d27847887d4c150a2becb293d0e1ce24e4a26bc93c345c2eae4c12b493c21f412fa2bc6b893c23c43ea60c8505428243c119e0d3905e4837cc1c0a4ebb06325189e10020c5104288390459494a27ba138323c3f1e0a4f04fb834e4180a47fab613c3814ea8e0c70ba13c2814c04d54278fe38205c54c20a9d06788234cea362ee104798cc8ac04f6bc70be7834e417926fc786fa9511c1816080b052597e1ca0363bcd3bf55af1e3ea66dc7054183a0c1b9e0d39388383bd41a456dc7869c833d441da7f3b285595eea8b8f08f10bf883bd45c8169c78400823c41be632b53aa39d9ec12e20e7105a0839043ea24d4706058292c17960c1b0bf8828643f120b91064582a2c1d16098b05058242c1a160f0b051582aac17360a5b05d58266c12a60e5312d98804c1c8a315315245bd1e10020c1b070d8246cbaf60c0b048583c2c1116178b04a582c2c1ce21f810478834c4a48e17f0a6a3c3bd4a88d75478bc58312c53660c0b07858256c12a636b314495c51efc8e0c4b14d983c2cbef57e478478825c41ce20cd1069885fc414960c0b042d8f7241ca60add043e8f8c2a48f08010478828243ea22ca505c85b11e3ea6501b3a23d38ac4e1954478400823c41116178b06288214412e20e7105048390418421f89151057e1e2f161f8b27c3c302c12165787852582a2ca0354787844d8266c18160f0b04c59c36ae70f0ef504488ca4410a143878bfb82cbc10de0e6f05a7834e417920c053cc35161e1bea44babcc3c37d4a1567f3b10769406ae30f0c0b044d91deac30f5e870fa7824142e9d5e87868282c14163d4e87a5859b92aed0f089b054d99a1e1816090b040597eeab50f74130fed85f6cbd6572878678833ec3f8e0ce704049921c3f8a0cb11d7182c4c7a2d648784a29190c11ca7a95151b8dcdc3f8a0e253bfd9002c1cf65ce304ed8295a9e0f1f533efd82a0c1d0617770fc782e7418ba093925039781c174a23b5044d82a6c1816090b040587d2c1d960a6b057a8df2482f64cab04005c41e11360a9b06058242c1016777aaf03c200415ea0d23044d82a6c1816090b040583b2c14d64842a503d101c114a0ba5057a8348c11360a9b06058242c4f9a0ecb05358b99a880f23b5044d82a6c1816090b0765829ac15ea0bd527fd82c943fca27cca7fdcb99c532177fb867885dc4f54a7b7aa3fdc200411e20e5104a88354416a2084f072790fee12026e92befdd39ecdef55dfb84008306c12360c0b07858332c16163e90bcfdc200410b6) (ReplayFast.packedGroup 6 0x431f8400823c4a9de0e5104a8835441be21f8f05278240411020e8f05fa9047c13ee746f370f5047e90e67e1f8bc58b0ac3f156e1f8bd88e11c11a60a2334598a66cc7de701f05de83b0c2f2a0f23076a8226c18160d5b33c5830cc1c1e0b3505f28263c8ee655930ffa82c4c6fe9701f8fa982b74dd9e0c1b070d87fa41816090b05a583cac1136175b045199e2c14660b3305218decc175163ef86788288cf6560b2d049682594131e0d8f18639c70c1cf6097b06bd8276c17b61fdb0fbd827ec3f4e08173a0987fd416da0c9d048e9d92c1012080f0fe88fcba95df0a7d0bf48332c1d960c0b04858306c1ab60a9b3f158228aa9df08f10fa9932bcf6de0a8504c285f7c187e0cdf04679d1bcd3760bf50fc99ecaccf2e0b3905b792c2ca6957b6f8fa9945bc15460ea3053f82bd4fadd636f84a58b1d4b3cd7d6f86298216c14b60e5b06058242c1a16080b052582a2c139617e9223787fa2a2df1f5333579e1bc1506098305ce83174476a6ecf044d8326c1536099b06058282c12160f0b052587d2c16d6098b0ff482bd4c8dd746faf079b83c87f1646fbde792aea88df2c753b755e1be15ea299b315395abc8ef6089b054d8302c12161f4b060d83b2c2fd21fe934e785da415ba1f950bf283b52975f6e7b315394ebead5e1f5323bd9266cde5e089b064d82a6cf4160c0b05058242c3e96179b06ad85d2c17360ecb0bf487fa4d39e4e4f06698384cbda556afa83d89ac2cd5f0c7f3e5751abe19e20cfb078385e1c3f8e0ce7040b85e5ce4aa0808be57c3bd4e72e4e172dab532beb59e08f10fa99dcbc190a0a8538578337ad15f08e50be285e7ae15f0bf505e4831941d567f2f86d599fdc17556f2f872193a1c1145772f867a930bc18fe20ed2297926ec9b9e432f07658242c1536477aa197c7fa42fd2083d04518226c18160a4b14989dbaa8a5f0d9d3d1783c8cb8163c9b044d8326c1536768727438302c1416090b0fa58306c2e960ecb27f55e8be14fa17e9066583b2c1816090b05258306c153629311d7e9b22a985f1f5329e782a0c1d06098305ce83174476a6ecf044d8326c15361fe90bf48302c1416090b0fa585dac16d65bcf3de7df93c10015bcf840085da416420a2105ba54f3ef1961fe90bf49a73c937655cf26e7c2b74e30e0c1aaae7c2004107a0e3d04d48af34ed3569cf8400829f41afa0b691e4d8c7ac1daa08c10fc05bb3e19960ecb06058242c18360a9b11da82b72b59f08ad053f5ab3e19aa6b4ea567c27ac63e60deaa967c200411e20e5104a89a03ab99f0df53d2b5b33e1802099d0bed835ec1c4e0b2706538345cf24e23c70fb885dc4a5c6774f062083684146a09bd06ca5dd3e1802099d042082f04146a0dfd046a5ad3e3f26093929a75cd3e179248d6a9a7c7d4c909e0bd30fc788ed411360a9b04cd8302c12160f0b04058292c1d96494f84c58b1d42fd21fe9077a9dbaafc9f299104a08230413694e4f840087d4c521e17d3292787e042ed209a904098358c18a5524f840087d4c14020a21059082ea43eea0a3d04398314ac89f0a6d16c85113e1d520a631d888904ad09f0d9d23695213e100208f10fa99a83c11ea408f0728825441aa20b5106f88293c1202088123bd91eecd90a089b064d82a6c18160a0b048582f2c15d60c1b06ad8336c3f160ecb2547932e4131e0f2d04fb9783c708e68b3056e99e2c19a60c430fd1829b418a608b304be8ea241bd14a8f870687fa490e609f7370787ffc2f620cad1c239a8acd1660add2a859a49c9d660a1906078ea241672576504075023e3ea66b0f06e998dc410b60a5b06058242c10160a4b0545978dad61f44bb378b92ad42fde48d7059c82f24119e550f37079a6ecd335550fa2879783ceded450fa25d82b7c956a0f2d378b8233c2fde69bb059c9ea948e795e0f85b29c02adc1f0b651b008335c1dae09d704ed87f6c1c76596ab507d703cfbee0d05070783bd4d3760d5f225d5703e100208f130078394412a20df10527827dc1792680f8fd885e2c3f160cf516155803ee7ee08cf05e49349c1d560dab05d5833d4cfef0c0b04858342c10160ecb0745947aae7ef6f7731b885f3c179254f6befbd3ddcaeee66f70fbd823ec1df609db05ed838ec1cf60f27063d8349c13ae1f710bb88d804b50e6abb217b9dbde15be0e2d04ef59bde19e264f72d4390bdc15be0e2d04ef9d8a443767dbaa17bd161cf9ef6371042d8302c14962c752a7bc3bd4ebcd64f79b008335c1dae762904ed87f6c1cf67dab2a3b9161c2efe0e2d067f5bdde1dea44baa7bbc5f6c87567a16abbbc33c48aee5d77073d835ec748209db0fed8335c6c025a872fad932e2baef1f710bb88c69c99725a8721d59f6aa8aef1f7b047d83bec13b60bdb071d839ec1e4e0c7b06938275c3ee217711b0096a1cd5764cb8a33bddcdc15e60b651b008335c1dae09d704ed87f6c1c760e7b0bed83bec19ea5076aa3bc7dc4ec526e5b3f9b5e1de936e09f6ac3bc2004b6f61f8137a39c51aa0ef1f532ddb82a8c1d460dd305278214c10b60c0b0525834e458ea75e6addbc200411e271b70728825441aa20b5106f885fdc191e1f8f0480822049ea60d3924db827dcd96e6fe6a4dbc2f24d84d71b78fa9972dc15060e8305e9821bc1d7e0e23044d8302c10160a4b069c8b1d4c42e0c7f3e5b8373cf3c6291704af5f2de1c0a58a6ae5bc24e4996d6cb785029f2aa996f7a57059785d7cd16e08cf05e483814eccd68b7af9b87dc4ec526e5b3ed59745cfe6f17513cb657cdef3c60cdf05029fa5aee6f56670bd899f9c19ea53372e9b85fdc165e086f3e9b54cde191e175f075f9f4de1a727a56ae9bc7d4cf72e6e37054183a0c17a61f8f069c8348c1136099b060583c2c10160a4b04c5978de58ea78a6b71bc24e4c2f65057047887d4cceae0c8507428261419be17f506f98e7ccaeca0b6f246b83694de2e17ef059c92f5c1816080b060d8dbcc1536090b07659a7141e3e61870bcf825142f8a08e505e387f1c13b61fdb076d9e78c66014bd784008222c1696)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc8418bc5928acfc3df041860d8386c1816090b044d85d6c59ea477ac020c219458ea360d172677e0610021fff06f98380dfb020c290514838a4166e08b70ffb824bc115e0daf05d785ebc18de0a6f79c0820a41a9e0bf552807ce0747020d4f0702822b415ea4aead1c0c24e415eac5012abf7f6063ea61fff5f408328c15460ea306e9833dc1dee0a4f04a7839bc177e0eff06ffba6042f9e0829069c82fd57201e9818702822b4c6e2085b052d8256c1816090b07858202c15160c4b05fa999fb7d031f530fffb6a0417a61777047b8313c10de0ebf057f82ffc13fe8681383f8373b0d030829069c82fd5e201da81b83fa8a05a5028a8106bbb320315031fff7e4082ddd9901d2818fff8377df9020bded140c7ffc171e178f7e40fd40519020829049b827dc119ecc81869c945fb1903d8810bdb83c3c1e5e08df049f8333d1a02b8816e8083b7b7103093938bf762061272a081049b827dc3f9e0d37046782f3c1bee8d014180919db4103df017b8082944146e0b0f578077c0614c20e3705dbabc0615ea7dfb059692a7bee039d016180a9c04191e175f28bf69c07a602090f059787f7c13eaab01233b99afcf0e1ab01861682eb4135a0adf243f8277ba603517f0bfb9c1ed12026cb6e180c2bd4893d8301849682cb415ea42beee80c2cb4fbf59d01857b8393c147e0af539df63406185a7dfafa80c3a3c14ee0cdf049c82814f95da501845695dab8a030c2d3a3882cb4b57db901ef008214c10b60a5b06058242ce97d890186169e5fbe2030b5d0bae831fcc37e0e03310b83834185a08ad2d5f8373bbc030c2d0456991c4cd7e17cee700c22b4dd358e01baf398dc3ec030bc3148082c8c3f7a0bdd056e698063ea609eb35dd837abf403367b29716e8061d5609ab06d582eac18160a0b04858342c10161f4b060d85d2c1d960e8b218b979fc3fd20ef536f56700618160f0b04058292c929d8c01bcf19f9fbe8039401069f8e1b4f0b59401b47f830b4bffe0acf5c0082d9481fdb801cc00823d488b59801877aa80046bc679e33d799e66c2ede1fef059c9f96c3f3da001845f838b41e7e5f7f2d4357ffe17926fff877a9396a9fff08012f7f83b9413ca0cdd0fdb82a043f3a0e5d30ff937fc656a0ef51e918cd8cdee617e8a6ffc7d4c2fa60d5b046d8302c1e16178b042d8352c1ca6356304a9587fe3ea60cd3077a91d6abdff42ff207d94bfc100275472d7d919dcf9c6587733bf8af8cdafe1fbea97fc2abc17ea4aeaa17fdb3fc91fe757f233b5b3fe1b5a0ead247f82004b6fe0a290757913ec135d68ffb87f923fe1dea449eb87fd5dfcf95e60ff8fce9bdfa81ff6af327bf8d802beff0d050fcf5bdfe19ea7f5aa7bfc3b5c461279e2abbfd1dfc1001677f85fa97f9a8eff0a2907148d28ab6ff0801233b9d51cb5f67ce306d683ab4b0ee097f36bfc3cc4d38e1f80babfc3bd495d5557f85028d28acaff30910445515fe1dea6756bcbfc3a3c17ea66bf05968263ae2ff0bf5335f545fe17ea6756b0bfc240c140a7e7fb5a7919dabcff08011d8085fa4195208a92771599fe1a720bc935935e9fe3ef60cfb077d8276c3fb60e3b06ab8345c13ae690aae3fc222c1996089b0428831442fd20f233c5d829f49375687fb567919da90ff0a051cae5c1fe1c06731ea83fd01fc59e645a6a03fc306c1c36091b06058242c1e16088b04a582c2ca0357bbf84819169ab77f0df5049c8240cf4ad73bfaf5f839faa77f08012a5f8226c19360a9b04cd8302c1416090b07858292c3e96174b07658262c58ea67731173586feab620df3070190602bd7f0ca305ff9f2fa9d7f76292e689502cd21566bf870696afc1a06449ead5fd72fc110a0d0f0697820fc1c7e7cbea15fc2814975d7cbf868199d5ab97f699f2e9f97cfca17d74bf840598dbaa97f6b3b0fa9592fe1cf6177b04ed838ec1c2e0cd7046b9c42aa17f0d03233b837cc140a431eaf9fc200414520e29049785ebc18de1f53068182fa419960ecb06058242c1ab60a9b167a998aaba7f539f07269a0fc15e60e6506b282d946c020cd7056b83b5c13b60bdb0fed839ec168e17db04238340cf87e0a05045c970fc987e095f0fa9988fc1ba60a4f3b6f588fe1c1e179f3eaf5f0fe1462555eae1fc36c486be6d66a61fc20043ea60a29049785ebc18de5d6b1d805a0fe1a060b353def85fe41a0a0e2f04af87d4ccfbe0dd30527837ccedbd67df87079a6ecfabd7bdf840087d4ce2be6ddf0514824bc2f5e0c6f1d80837ccbad56ddf8fa99877c1aba0a83074182f4c3f1e0b9d062e8348c1be60a052c4f5877e3ea646df06e98293c1be60a053b6fd8dc410b64b9f3af351b7e100208f1286f839441aa20df10480822041be60a0523dd9d37cdabe0a0eba6fda13ce03e692725778314c1e460863044d883c4cf1550df85029f57c1be66f170bf79b57c2f3e0db10be29167c3fb617db06bd8211c1e8e0b71045c830c4dacd435f861882dc2fabf50ab06f992c7adabf0a3104a29967caabf0c0106bd82dc41e420db13ccf833044c01715fa55a93e7ce0be1f53252f82a8c1d460a4f04f7837cc140a7fa7062983c941d4a2caea52fc281410020df33d2b82404101e4b0b1dfa8390cf996701f07528228c2fd25765044d835a48415705f8400828a41252082f06f98f7341d4a2062a7cfc7d4c2eba0a83074182f4c3f1e0eef2e9d8348a973f0c0b05258b1d2a73f429f0bd7831bc135e0e030496985ea9b3f0cf1067d8205c9e3d659f8fed9167e144652aabccfc3004fcf60c60b4cfc320c109e1faf0fef85ffcd53d419f860d8386c12360c0b048583c2c1116094b058595eeaf53f0cf106b89dc7ad53f0d033d2b52a7ea15647bb049682814a75d429f8481919dcc93e549f3ce19a70ccead549f84968363ac93f092d04ef5127e2eee0cf72e955627e1136099b37678302c1e1617e90ff48202c1496098b223753c7e636a0c9cbb8fc32c4636a1f8cb38fc303c69f60c3333c5836742ed14b1fb73d94ebae63f08ad278354c7e18264ff2b18fc310cc89d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbff70a07a84611e21f530fffb1044110a0a8506db82edc121e0b0f049782d7c17be17df061f824e5ae820cc904148233c180a0df506f98240c57da7f2f2e3f710463ea61fff400887d7411ba09d3067b83bdc149e094f071f837fc1272d7410664820a57ec217cec008c7ffd4fc20b5d0bae85ddc11ee1f8f0627820fc13fe093906f9985fc1992b0e0d3f0c37cd8dc209394df0829841c6e9760cdf0c7ffddd82f3e10bc782ebd49c1f3e1c9f0829443feeb760c9f0f8785a3c2f5e1048182814f5d6bde1866583b2c1816090b06ad82a6c19ea23bafaf0c2004c2fe0ae5077282794111e0b01054087e741cba89e159b085fe43f2609037a00627863fe609030502a5003a3c30cc90414a0783c3c30d0f069787d7d428181e18400bbb8414520e2905fbb4b83ddc30801537082b941dca09e5044782b3c12060e0537ff69b861bea90e0e370c30e42ecaeec15570829443fee0a8f50a06ab861002f8e16270828a4125292e0e970e9d841a9d92e185028240cf5d60ccb056583b2c18160a0b0485837d414560a9b46108228c105e0c43059c92dcc185da4e1865fa850389c3a14106fab7d83f1c308010fff8360417020e370687985fc2f1d88e1847b83bddc281b0e186fab6d845c9990e18400823c542820e5104a8b358413edbf618602b1d83bec30801057283b9413ca0abf058087e7494b5b76185478313d42819761845b831dd4281a761877ab4d838ec3c9410481837cc1bea8e00edb0c226c13360c0b07858202c1496098b280d6cd863f26f660e9b0c23c417920c0504f48332c1d960c0b04858292c1516641af6b0c5e445bda088ae6b0c301490e6178b06058306c769ac840f2b0c22442f86c161167a883b410a21791079282785e2c20f231db08226be2c33b4d6ce08286c18320a0b04958336382c30d5b0bad8302c1216089b070d8ed341a4667eb07218cc83ecc308f10fa9b98855c42ada10542836dc121e092f05af85d7c2fbe0c3f06f9aa10419be0d394e309509c3fb617db05028240cf3c608cf05e4ae80457d99c618678823d42fea08350481919dc956a734f246b92b3c119e0da53cf19bc5c1db60ddb0bed820ec2fde09db05ed87f6c18760e7b05e38259c2fce0b4706f3833ec1dae0c470733a0e84141a45ab04efb8e8410120c250472825141e3e08b969d0835c42f3e77e715b3839a43fc617e922279bb3c1caade40e9d0c2dc4f53e179ef1d0c33c43fe276ab26cf60e863ffe0e4d0656838348d5e222334576b68610020df354d0828a42f5e0c6f069c8240c76020ccb07658302c12160df506ad82a6c4775a9a1d0d087d7419ee0a4f069c8281412060df53b6f68687ad420b5d0bbb87e3c173a0c5d069c82814120623b537678226d3802099aeb50faa857542faa104008260550820a76fd50c34e5fc41baa1840082e0550820e8ef550c33541272d2a10672821dc191ea140e950fbb04100208f17f1082e041ca20d510440837d4140a09031076919dd4c02812104fb9e78c1db60ddb0bed820ec13b60bdb0fed830ec178e096705c382d1c19f60ed72a138399c8ef6f041041a8226c19360a9b06058282c12161f4b05e58356c19b60ecb0bf4839a50a420f250752b2c84c63e678b06ce92c2c2ed20c1904488b1cb964308d30fff832b4a63e24410619820cdda420c0f2a85835a48da60e0f35e98283bda43095905128286411ca5765040783d14128a439b0507831b4bb4585219dfa82144e70e080f05088303cce3e4cb905068383c11a617c53d4f8eb8c3fb20d7305fc60486179252ceff10c37d5dc427a5720cf8b3cbdc431f9d3fad6b88618520f370bfb82cbc195e086f073796efbcc438a21061483cdc2fee0b2f0657821bc1cde0df3049c82815b0818a218400bdf042f020b3705fb824bc115e17af0637834041902085d04aeaa1041be609037a106308613c27056fa10c34e5c0420e0505e493ffcf5d60ccb056583b2c18160a0b04858292c3f56176b0bd582dac15160dab054da8083c0437b2b06a7680861e5a0d2d048a8255419ea08f10451831441dc20f35290d85fc3ef83c3c171e0834e41be6cbc10702a6f0550820a77048190c7c8ced9bc184df8e1b59c020d3ee5e0f4f0470da0acf2ccd834fba783a8414c208273bc7830ce5542082cfb87830cd54960afb05cb820ce5043b8323c2ebe0ebf05df8207c14720df506f9ae703cb830df342e08240cac5585c1b0bfa6104159db9c1a19daf903b3831f5305e585f2c3f96082b06058282c12160d0b044d824ac1c361f5b0591bd8045209bec186f9838155d82eec18481923fb5d830d39736083394191e175f075f82efd3181e6c18400bcb04c2fe0ae5077282794111e0abf04df82c043f3a09034a007cb0616be17df061fbf303258309596660836dc16be175f6ba07f3061c0a0bc9343f9349c59e63091075573306100208f1726082e0413e20c8f6ba07930711820ce5043b83afc177e0df36460a63061a720df505e4941fb9183e341076762307a1820b5d0bbbb5d03a18308010478a4d055682f74104c08398412c20937069c837d4893e267b32bf8b3cbee8397410567b5d061be6617ecba0c34e417920ef50400b050415ca0ee504f282c043f3a7c9ad5a0c7d7419ee17cf06f9838141206687ec9a0c5ec53081e341f2a082d742eba17770fc7821bc1d7e0bff05ce831753082ce41063f82bd412720d0329df79507f2820af70727829bdd081f941c4a0830a41e6e17f70657834e592830ef560a062507fc820ce5043b8323c115ee141869ca85061beac141ae679067c7699fe418fc9a61037c832c753ddf779061d860b7d07918eb241e35ce4186789606ccde6cc41732087fc4e549e6418678bd104a726e2410fb885dc5848208b10404833ec1df61fdb071d8345cf24e09d73705789061cf6fa01325f7090618020c31062083b6cb7d609db073d96cb42ee1cc41ae6894b8c9d7df441a35787f6c2fb60d7b068b9b33c3ee2177129719e9fc634dd84184819f2bb308309033d957a1061b7e5bbed420c3355bf01) (ReplayFast.packedGroup 3 0x8010478b424413020e6104b085ddd1e220cf576b0742477e220b5d0fc7833d50082db6106f98b9337e230801578882e05de23090347886bc46120660ff4788f9445ce220a51051b87fdd4281e7118400aec4414520df35ef08ec037623eb110fbb8213d4281eb118fffbcc4416ee178f22bf7cc4726220d7705c7a8503262308010478a54441ca2095104f88343c191e0e4f06f9aa1057542b511067abe4436a230c2d0fd69e1db2a2348ff50a079446116e0a61071b82edd11c1f911f308837cdd22217b148707a44613ee082937f385f6c3fb60ed71b0091dec11360c9b06058282c17960a2b0502b9584708e0c0f050caa6841672080f1dfa83a9451d9e611f5088328c15ee0e4f0537828fc1b7e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbc9714883aac1b560bab06058242c1a16080b076583a2c1bea51eae348c233c3f5a0829460085f6c3fb60ed71b00833d4de2e4ab50bf782ce4d376f660f148c34e417922bece148f724539220caf0737bb243b9230f374e48c24e55921ec918437b8503592308016a4885e042f5e0c6f77887524771221f5d067b8293c1be60a0504819f3db7123) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x17f74e486364611e21f530fffb0a44110a0a8506db82edc161e0b2f05af85d7c1bbe0bdf0bef87f7c187e0a3f48c8aa10419bd9191866a824e43f260df30481828158d22) (ReplayFast.packedGroup 0 0x9d910614824bd39219d918478a36441be2))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 4 ||| neg 8 ||| neg 20 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 60 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 4 ||| neg 8 ||| neg 20 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 60 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 4 ||| neg 8 ||| neg 20 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 60 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103)) (b4 : f 4 = false) (b8 : f 8 = true) (b20 : f 20 = true) (b27 : f 27 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b60 : f 60 = true) (b72 : f 72 = false) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [8, 17, 41, 54, 65, 77, 79, 90, 99, 113, 121, 144, 168, 193, 206] := by
    by_contra hno
    have : (pos 4 ||| neg 8 ||| neg 20 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| neg 60 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 8 : Nat) ||| 2 ^ 17 ||| 2 ^ 41 ||| 2 ^ 54 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 144 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h8 : (2 ^ 8 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h54 : (2 ^ 54 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h8, h17, h41, h54, h65, h77, h79, h90, h99, h113, h121, h144, h168, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 54/2=27 by decide, show 54%2=0 by decide] at ek; simp [b27] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

end Packed33Bank.L0Data

open Wedge in
theorem coord (q : Word 6) (x : Nat) (b : x < 64) :
    pack q = x ↔ q = (fun i : Fin 6 => x.testBit i.val) := by
  constructor
  · intro e; funext i; rw [← e,pack_bit]
  intro e
  obtain ⟨v,h⟩ := recover x b
  rw [← h] at e ⊢
  simp only [pack_bit] at e
  rw [e]

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L0Proof : Packed33Bank.R1.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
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
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed33Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L0Data.link m sz extraU0 extraU1)
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b27 : CertH5.Sinz.extAssign p w 27 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, true, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b4 b8 b20 b27 b32 b38 b39 b45 b49 b56 b60 b72 b84 b96 b103


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xa981ffa07fd0dfe05fe80ff61dfc0dfd02fe867f027f700fe0f7e83bf40df835fb057e017e873f419f809fbc11f801fa1f7d07be03bec36f816fa037d0ebe06bee057c097d00be879f039f6067c1a7d053e809f071f7c18f8129a014d023e043e87936007c0e4d0fde819303ef70d2603de86ef41498049b0e2605de831340778089bc1098009a1dbd0fc607c6c1b780f1a1b8d05c601c6e05bc09bd0ec683630163601bc098d0f5e806303af7e1e8c06bd0d5e83a301a34351b0546055e80a343918191b812302234011a1f0c02bd83c301c34361a030c1d0de050c090d0086872f078360e0c060d05068083070370606065e810341018001b0ffa07fa81fd437e817ebe03f404bd045e877d037d601f41ef5077a802f02bd7017a0e7a823d43e7801eb0fba07ba81dd41e7836ebc16e806ea1d7506ba02bac12e80e7a01750d9e0f3ae0e7406750d3a829d071d60c740475043a801d02cf7f0fda019e83ed43a78376a03b5834f014f4127a1db40db5c0b68036a1eb5075a009ec3c780d6a1ab5071e031ef055a015a872d41968096b045a0d1e802d414783e6b83cd008f40e6a1c3c1b3582cd00cd43a6a05340935f009a061e878d408781c6b041e031a868d41468046b870d030d4086a003c0835800d07f541faa07d41bd5e1fdc0bd507ee80f5077560dd405d504ea807507b57036a03ee86b5415a805ab0e6a066a8135411a801abf07aa03aa86d5416a806aa1d5583550155412aa01541e55c1ca80caa1a55052a012ac38a818aa0455042a002af0fca07ca81e543728172b01ca0eca86f741b280b2b826502f7407ba01941e9583a5077740d2a1a940a95f014a0e4a832540928112b004a0f8a83c540e28362b82c500c543a2a0ddc0d15814501774122a01141e15e0e1406150d0a8285008561c140c15020a8205000570ff207f281f9437c817cb01f20ef2837940bc813cbfc13b803ca1ee50772037286b960ae402e50e728339013970472007287d941ec80ecb0db205b280d9403b83acbc1ac80aca096500b20f32c1cc80cca1a6505320132e1c640c6502328219001961fa407a50dd282e907b77c07483b4a0da502d204d2806961ea40ea5035286a902a9701520e52832941148014b0f92079281c943648164bc06481dba06dd0e920692c35b80a4a0add04920092e1e240e25031286890289602241c25061280b701097e082400250fe283f101f14378b04e200e287b141d880d8b82b100b14398a1cdc0cc5833701314118a00c41f45e0f440745026e86d102d16034408dd06a281510251700a2006e879141c883ebb07ae03ae81914348836bbe0a4402450e22831101116084400450fc281e106e1701c205ae80d741b083abb06ae02ae816141308030bc3d0812ba0e85034200aec3cb8350a0a8501420e42e0c8404850442802107c160f040705072e86c102c17f032e01828741434b814ba025d8341071740a0a09040105c1c080c0a0c5d0d020502c0408380a0c0502020402f0002022e8217400b83ff307fc03fc86fe417f007f387e7077e41bf205f819f983e7027e40f3a1ef80ef9f037c0d7c82be405f039f3067c027c823e401f03ef386e703de40ef21b780b7980de075e41af205780979e01781e79073c819e069e61c780c79023c82e7021e7003c0fdc83ee40f70377301ce0ece82ee407703b73f06dc02dc826e403701b3a059d872e032e4097200b81f39c1e70133a07390d9c059cc06703a72019d0f4e074ef034e0f1c838e40c703473051c011c870e41870353b810e020e400721fd80a9d80a7072740fb20c9c09d9f024e044e807643db01db3036c0d6c82b6405b039b383360136411b2009c1f1d803607d641eb207581b59e0b5803590eac83560156609580f1d00ac879603967032c0d2c8296404b038b3062c022c8216400b00e3bfe1f980f9903cc86e602e6407330d8e0ecc836640b303d3382c701a64063a1d1c0a99872603264093208980099e1f180f19038c86c602c6603181d19068c814602467008c0f0c838640c301a3b0d0c050c8086438301833e04180819000c87fa03fa40fd305f401f4877a41bd00bd3827a01474123a011c1e1d838701874343a0a1c01e9e1ee806e90d7482ba00ba61ce804e90474803a03da703b40db482da406d03ad306b402b4808743838183bf04b400b4879a408381cd20669869a029a404d20c680469c10d000d21fa903d40dd4c175007521da906d402d4f04d4040e87aa41d50003b0ff607f681aa43550155381fb00aa437da0bec03ed877b037b40bda00a809edf00f60f7683bb43a501a5302940494804a43c501c53818a068a4145206ec0229870a030a408521aec0aede082802ed0e76833b03f2607c81bc905e480f20772706e402e4813b4139003930f640764823b40d903593f803b07db4199204c808c907b6c0ed801921f4907a403a4e1b480b4901a48752035260548094900a4879203927819206db416da036c1a49875b035b4149202481c49c1890109200490fc407c4c0f100ada096d0dc400b6f879b00e243b120d880e6d81620262403121e88066dc34d81d120a6d03440544c05101912026d02440444f00440f8483c2438d80e130d840584831b406103a13834201424121201081e09811b038240c121a08086df801b0282404121c080c090204c3f583fe20ff103f80df8e0bf003f10ef883eb01eb61bac0bad06f8817c027c7807c07bc41de203ac06f186bc02bc43b5a0dac02f1c0b5839e209ad067800d6c3d581d5a04f104780078f87dc03dc40ee21b700b7181ab00dc41ae205700971c02e03ce20e7103380d38c14e004e21c7106380d56f02380438801c43f601f6303d80dd882ec407603b63836c016c403621eb00eb181ac06ac4156202b01cb1fe0cb004b10458802c02ab43e630156079881cc40660395b834c014c4126201301e31838c018c434620a301c31e0c3004310418800c032b61fd004ad045683f401f470de805e880f443ba013a300e80f6883b4401580da3e1ad00ad1016887340334604d008d1006887d403d4703a80da887cb41e580e5b05a801a8875441aa00aa3c12a03ca20e510d960328c34a014a202510e280596e04500851002887e403e460790032d0e96834b014b7e03901d9106c88164026443d230748034886a441520125b80a407244192204900891802407c441e2207101b11e0b1003110e888344004b609101e2d0f088384018470d0805088084438201c5b03160d16828b418200823e081000110ff083f801f86022c1be10e1682f800f870ef006f08178413c003c30f70077081b8435c015c3c185805c2042d0e700270c11c03ec20f6103b00db0e0b6003610eb08358020b605600e610330869802987f01300e308318408c0005a086187f303f340f9a1fa00fa1c0f4037420ba101d00ed0c1b400b4209a100d00f50f0750035086f341798079b0d50055080a8439401943812807734114200a01f2183c801c841b9a05cc1b21f05900190874841a400a43049004e6807343c401c43818806884144202201ecd83b301b34359a1c200c21e04200821001087f003f0607c01bc101e087700370702e004e082b3403803d830760036086b0415800583f0e600166833040980118200c187d0073341e8207401b41c168006821d4106a002a0c128002821e4107200666f02660320823343480148301200e208310408801083801007e04019a0f80078187d303d34370203801d81f06c002c08260403001d0303400d4082a0405000e9b872006d34169a034c0c8181200220401021f000f01e07001b010ea682c000c061d000d01028082400040706a60f0081804340014030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x162904948323c2ec61e790bbd823ec2c360b1b04bd887842e120db89224c7d94130138498ff1820cc404130498b998206a40931775058182d944a6137898ef1831e42f713b898fa8825c2571316b30fb94ce2616620cd115504f626162a098096c4c374c2fd935898f7682a4a4b130cf105568a2246c121e43066d85b6c3db609db1b208586c16361f1b064d85d9c43c21f2705b38f42251131e430aed87f6c2c360c9b04e382c9c2cce0ce70f0e824747a131efd1e044b42619e20cad066a82c1c110e161b0f8d8576c3db636098fb885dc41ba23bf09504c2c0c15853209858187dac15853c09840985f8c17c608531c04c7b4c1525280985b283152601309eb0b8c8ffc62e660a8a97f8c286c2c36097a93f8c35b415253bf184588302257e31719055987a2a47e308f1046485d243fe135f1866d8586c2ef539f19b2085dc253e308010ff18362c2f561f9d1fe087ff457a216589578c7f8c3bfa0bfd0ba14f3c6155209e89678c7dac6f2216709278c7f2c1356086d0b9a4c3c62cda0c089078cdc4415853f7186b9825c25ee317331bb8c582c3dd12771848e8a98415252b718f0e8cdc613da0c0891b8c33c410260a450b22895c618120a930fed8c5c619360ce690b8c586c2ecd3e71868187c4a5ce317190ba1899c66302168a9d38c5f0413012a718b99827ac44e309030f894f1c63ca60a929638c23c43ed608eb0559826cc2ee6167304b8858241b2137b184008b18413013bb184008219418ca084306888330c4b020c7492d8c58e412f139b1850d8346c2c360b1b04e38239c788136b19f6887c4a4d631f6b1d58c2acc5563090b04f44cac61b2222b18fe5822cc10e52cb18aed82f6c2c360b1b062387e1c4ca120b18aed82f6c2c360b1b062387e1c3bea0c8c9998cf4c41585233184d9823aa7a63255104754b4c62eea16031298c25547263271105614a4c611661fca9898c7f8c3f063fc11cb087c4a6c630d8b0bd58ff042cb12a318b9982daa646308f10ff187fe4180a0c589a18c5ccc11e63cd09c18c20043c820a4104b88ae441b212fd18f0d8246c3eb527d184ee827a277a3173306b94af463f820c5899e8c5ccc2e1523d1860482e9473c215da9ae8c2f2c13660b0b04f44a7462e660b3298e8c260412621ff09f68c5ccc13d52ed18f89826cc2fd526d1851c85ce275a30b6b1568c5ccc1b1532d18421835d419853cd1847887d2416921ff09268c3474147a3d509468c33f4173d30d18f8f8355c187e0c4f0b7787f7c10ee0b9f1f2885f3a46a337910fb54f5463c7a1e5296a8c2ea41b52098492a8c26cc2ce539518400832cc121621519b10826027ca308f51d284b9462f561f9c9b28c33f474a126518efa8223274a322c11ae08df0444a31fb30b3985ccc136617ab04f5823ac7d41305186398ec443ca93f918fce8be462e6617aa9bc8c2acc2ee527918664823d413212b918bb98ce4615660c7291c8c204c3c86226096c8c7c0c3ca5359185598964612161ee89cc8c2f6c18112991858d85b6a63230d1d0bde82ef42fa52e91944087dc43c720bb90b184aa46102615db0fed8586c19361dfb04e38339c174a091d0f0e879b477c12f1186618dc463caa27118fb58ec46156609ca9588cde043f39331184f482b0c12162d11855987daa6a233e8106044944619e2081305ed85fec178e08e710f0830243c3a1e490af682e942ca60a929e08c5fec17492c118f2a8d0463dd2241185e5826cc161528118b9985c2c1b163fe18af4859625fc336e1058d887824fc30bd305d24ef8617a60a9295f0c33c4102615ed0f2482a4c174a17671cf0c586c3bf529e1858d82f1a63c315ed054948786178e08e71080824726dc30d1d05138259c3eba32e18ef185ef42fc53ce1847883094131208709270c2bd4123938e18400823c413021ff1041085d2413213761858285e4a4ec31765069a4ed86100208f10530859842d213d618ff18fe0440420ac292b0c33843fe13961843582acc3bd531618482834e242c30cf104098576c2c76176717504e986124617929530c5d9c64c3161b04e3489863f260c829e30c328c13ad2c618ff182ccc40c235c09c30c7f8c11e622c11030c5ccc3bfa0bfd15804de861a3a0bdd061e85f8a57431785062c4ce867f020cc31210833142bd60beb045985acc17160c8b10c04fa867f0232209750c3024152626a186588351412912aa184008d00411e122a18ff187ecc2ce6173304d985c2c1b1617ab04f5823ac7f022121189085e741a263d2106628b9027a4329210581857a41a2208430b2c4a48610861f429890c210c484121218400822042cae32209b10c31a43dd12621848d835ea7443161b1510c286c2f0132218ff18908417fa3fc1182087c4a48431fe30fa18330c3bfa2021861987c4a7f831fe305fe8cd026f83080104788eb0413020a1104c88a50411921ff09ae0c7f8c16660cb30f5985ccc156609b305b5877ac18d62f409d60c23c4428229410ff848b063fc608f3057987bcc2e660ab304d982dac10d617eb17a0cfe043e260c3318208330c66830b830fce48d061a2209909ea0c33c42d9209c906044950611e234410ff14a5062e921e1104c84850611920b6106c84b90610860cc29b20c336c2db6161b058d85d9c178e3c4190808787258831f230fae4d10616261ff09220c23c43fc60bf10f894c10618660a0305614fe0610661f8306614de062c060ac293c0c5dc43ee216b119c0c7f442f0123818421834443e860a7512c0c2dac2e660c2a94c0c2b9412a93181845985daa430315e9062c4fa062c3615da9740c7e746d0309810635826cc3d652a818b8482472650316030fa148a062c360b1b050d85b6c490317810b5885dc251030c01068d85b6c2f020ab10bb84dc06185617330be54ec062c360a1a9580c2dac3e85330186008346c2db617710fb882ac4720317d10bc04a4062f0a1f830f2c48406600208129f00c30041a36167b05bd85e043c7217d106dc48806100208f106178d00613021ff1065982acc15e530018b19824cc1525) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a31114c4b4d62cae0bb70afb8357c45320cc91262484d64c6a32350ff38a8d42c2d263585ab82b5c546b0cc918dc4c8d67faa1e7705818c6e4104a23f105618a0d6546208f2981ac7a44406b17330fd94ff561992291497eac30041a3a0afd043e8db542f020a1b0f0d8586c12360cdb0fad87dec3cf20b790b5c87dc4176136d58f21830c464893ad586008347410260d1b046d823ec3f0e0d4705138cc042f0215f50fae830c415fa087d0fde82de4176208cd0f7682a4c2ece161b041d8261c54893155868e8204c12c60b631b2ac2a4c3eba08e7152ac2c6c144d32559b708778c163609630bb187b1c70ab0bc7142ac5fb42c393055868e8217414ba08a319ca8778c12c63da910ca4ce56180216670f338586c12360a1b06bd85e041862323890cac30041a3a08130bf18de84107a20950bc0830c410f2097b05bd8586c163617670f738f1c2412b0813050d8346c2c360b1b05738239c78e1331586008599c3cce161b048d8286c18763ca4948ac30041a3a081312528d994708a0b1b051d82aec1b7617fb05e382a9c11ce1de705d2820e42fd221651fb28bb942c3a2ca50bc08286c3c36161b048d8599c3eb61f7b0ef182f8c2e46087d193482a4a5dcb0c0106788204c3c86096d0444835b43fda0a9304418c6441b320be304d48e8842ccd3f658600833c41a3a1e430fae886943c4e096d0444835b419360883044d836641352178090b2c258c16c63da910d24d99618020d1d0514858a412522085058d85fec174a0839040789e942cce20658b0d85dec699217630f3c49e96102608e714d28258c2ec60a931a6485c8c2c36097b05dc4a69617c60d7d1d284869618020d1d1c2287d7416361e27051d8326c11363ca58bc08b296186209e105444929618020d1d04098790c610a3845058d8256c14760abb043d831ec2ff60d8704738779c17d20ba5061c8a3143eba082706138789c2c36091b064d82a6c12f616670fbd8226c2f021f81061888f1415120ac1043c85c8c1526096305f1835f45d8923c58678822243fda3da906e08258c2fa61de304ac82ae43cf12ec586008204c15120d610560821e42e460a9304a98afa4498b17330fd983642518b0c0105b1825a4788a166706b38586c3e360a1b0bad85dec2f0e1e47044385e0416f20c3105d88d914548a0afd056a4d9162cda1fed1d22c57d411992a458f218c916151215e1057a4f1161a3a0be305de822444cb1384586008347410261e43068d87a6c11b608fb0fc38351c144e09671b7085e043eba17230651830c416c615f505f1821f415fa1e7905bc82ae417620dc10466857843dda0af51c42c2a4c42e209869842cc6e42fed2085846d823ec2cf21e790bb182ec2760b08130f218256c10f60bc706d3822442c3a1ed906e98290a620b0c01067883474780a16290494895247252098d0fd88ab22780b0c01068e882e42f4a16650f328325c2c6e0d0f0bd78587c163e0c5d0f2e87f64517208f7066487dd453f231b906a74a7e659f2096706b382c6c3e3617fb044382e9419aa083904f78d9443d9d2cf9840989ee47f72161b0bad85cec2ef61767113c82a4c12c60be31f3c833543e0e0b1b0bfd82f1c174a1e1d041c87bb42ed22bc89f3cc790c3dfa3a510b9387b3c163608391e08489e63c86172306b685f8c43c20b1b0f8385c9c19aa1efc9fdcc77ec174a0839185c49ee610260d7d067e82f8c2fc609ef04b185c8c11aa0a9310b882c1a63730b030570836443f6616730b99826cc2f5609eb04758e12411860ac30b9e8e2e611fa1f9c945ccb4244b1130b99d2887b3a41730c0106788204c78d2095304498258c76d20dad04b6822242cda1709111c8228c3bc637490f338586c12360a1b06bd85e0464730ba9043c488e618020d1d04098790c5ed20b1b04ad82aec1b76087b063d85fec178e0aa705d287874110609d90fb687bb41ba6089104ba8e96461b21f71066d82b6c13b6161b048d8326c1436177b0b4d8281c16ce17811c148778a61b30c01068e8f964107217e906cc826a42f020a1b0f0d8586c123616670fad87dec17c60bb1043e82de27cb31e4305f4830e44cb309690f6c4e96618020d1d0fae8209c184e1e270b0d8246c19360a9b066d8599c3eb61f3b0fbd8226c3ee21de305f185e0417620d7d0fc082de412f20869055c85da41b82083906b28dba45e322a998f2783324743122998400823c4166617b30479826043fe20931054a82c442c412f198400823c419923e19120c8b8642e66086506328225c146e08f30615821d4423309110ff84f86674320bf6970cc90642e6632191d0cc2c0c15c22218990cc7d3c78312219995885cd2783308cf0b0b82b5c57d1241985f98582c16d62fe9056182f143dd12fe985818580c3d520cf904f44afa6100208f10ff182ccc11e609eb04c087fc470921f1306088240c666209909b74c5ddc13ee15f70f3b87dd415c20b030b9a85f2c3f9617330459827ac2ed63f699c2482b0a5ed30d1d0513898a43eb93b69868e88784123a0b1b04e38236c11f60a2704b38cc042c361de305f18279c11461f5d043e8c64464d30b790f7682ec278d3081315548f6a443c2091d139482c6c138e0dc704518259c2c36091b1bd085d9c2dce3c709ed4c347410260d6d054985d9c11ce161b058d825ec2cce0a270fae8228c67912aa98678834741026085d05b189ca412da088906b6859b42e120a9313148dca6163608e69394c204c43c2091d058d8271c6dc2161b0b9185d9c152539298b3b837443ee228c91f14c988415b52e298556822b419ed26298600834741a361e9b047d8581c12ce36e10bc08e0a617c6087d057e879e4102a0ab906e04df2611b608fb05d8825e257930bb105bc4cf2618020cf1068e8204c1ada1709043c82ea4107a17810af18346c12c60b1b047382a4a559334c90b0d825ec138e2a8114644d3262eb6177b05d8859e251930c01068e828a412520db897a4c7f741b81374986788347412f609c70b33824742fc61709041e821e24a930c010678834741452) (ReplayFast.packedGroup 6 0x3e63855e8330a5cc70b33065987acc2e660ab304d98582c16d61deb0635827a4709228638fce87b7415852063840085eac18d6173304d987ecc3d66208306c848e8e16660cb30f5985ccc156609b305b5877ac18d6384915884ba8e3bf617fb04038586c16360c9b041385d9c12ce1fc714e14928e3f6637fd0b998580c5ca120a385fe87d0a7e4717290bb08a97413d12723868e8226c6c460c9b0b7e82bf45a471e270fae4d48e1b5a1f751d0c4e48e19fa08f51a088595242470d830fce4f88e2f520db89711c5c2418113623850d8346c7362161b058d8599c11ce3c0910f04d08e19fa09369211c30243dda27f09411c8b0c1001302395688582a404717ab1aa185ccc3ea23f7093e1cce4412153bc38510826025787097115c48342a478708010be4820a458060bf692e1c5f343f9a179e94e1c3474115a091d0f0e8f0246d870afd0b7e87d72758708a30fae4ab0e155a17d10fb848b0e166629f104c04b30e11e60af30b9982acc2c160cb31061c7ba47e87080105348d8843f3a3cf104c04ad0e16c61f5c99a1c79c412e20d3119c44b50e2efa38b89aa1c23c42f56086b0b9982acc1ae60af318214b90e3fc617ab043585ccc15660b6b0ef58fe047ce23d609a21c5ca4130124438ff1877f417fa08c29821c7fc479a20d310f384be0e100208f10fd28219414ca0897051b82ebc3eee1eef0ef78332414aa16cb04e585ccc156608f30f95831cc3fe20991069882e243f192c8386b98be446405248386c889e445107161110414c20e15ba0ac29041c7d8413013f038400825543caa3603067287c546d0133038b6e832f43f393d03867e8e18458c21f431e988df025207099106c88a5041422176115504d80e12aa1e55047285c543f3932038fbe82df43f393c03901a8362a58070b030570836441a3221b504394c00e18221ff09001c2b8419920d9097fec210c159d37fd8fd9859cc2e6609b304f5823ac7ed13dfd8b918794a5bfb0dd5055a4d7f6620a1e750bec830041a3a3d6d0bd2859943cca09650bae8325c2c6e0d0f0bd78587c163e0b81062e879745f3a08f71ebe8a8d41a9d377d85b28812412aa2b7d9c248fb442d95237d8488826427afb08130ff48c6f412c617631e3e82e943bf608070b0d8326c158e17670fe38c9f61526227d86b68a15278fb08390f678b8f4777a365104f782b54160e1f070b0d82c6c158e38549ddec204c3c86096d06b682a4c2ece161b05838261c15aa0af498dec33c46c7a096d0444835b43fda333d0f2182e943bf60bfb0bfd8586c12360b1b0f23826ec194e096704668220c3bc637c9055c82e62667b0839171e82f8c2cce161b0bad85cec2ef61e470bb48233457912e3d86be889726c7b08131d6e8599c3cce09670b0d8246c1636175b0b9d85dec2ece0d7b0b7385fec178e0ba50b0e820e43d9e1769067c8332416f21e3105d887bb415260d11140e826441aa20c731bc8821c275bb1de305f185c8c1afa0813067c88974174a1dfb05fd85fec100e161b048d82c6c1936175b0bbd85d9c18761fc70549858743dda0bb11be48332416f216b9043482a243dd20d61152ec242c67220d90912ec23c410721ecf1c3087fc42e220b8514a08210c50221fb297cec23c410261e4306e887dc419b60adb0b6d87b6c13b6161b048d82c6c3e360c9b0b9d832ec2ef6176704f38216c187609bb06bd8329c2dce17fb0f9382d9c174a2fed041c87b3c2fd21769140e82a4c12c61de305f1879e416f20d7d0f7e82ae43c621eb11c30833d417de1ff111f88220c2e220b850676836643f120d61181a857ca503b172306b68794c1132087897f6c204c3c860d4f1cf68258c1526172306b68794c151208b505414e7b610261e430ef182f8c1046172306be82a4c12a62ced054485f8419ea1efc9676c7f8c1b5a1fed0be982c0c3d061f4305b585dac2e6608b304f587fac709237610f894f5b619e20d1d04098790c60aa2c2d04b6822241ada166d0b8487fb45c5a315517b482c6c15760dbb063d85fec1b0e0aa704738779c174a0883054985f4c665a21ad0fb88336c13b6161b064d8209c16ce29ad8fae8c64417c521ad868e8790c18720c4304ac82bd43eba082706138589c2c36091b0f8d8599c3eb61f7b04a38211c17c60b790afa83554119a0bb09996c30041a3a08390bf48bb941b321f5d04d48789c2f020c9b044d4b8b618020d1d0b14824a4725228c90fd88819412f52c2d8600834745d9a0bc90b14878a412520c17046b8243c161e0b8f04278257472521fb1104282c6c18f617fb05d28d9943c863b05061c4bb3618020d1d0409899342cce1e6704b38cc542c36091b058d8286c2cb60cbb0bdd8209c2ece0c3b06bd831ec2ff60bc70bc087d74174a161d061882a24158208790b9182a4c1ba608911f2c49936180239f518268374466021f71058d8336c1476161b16528a882609b0c0104098790c551a0cf515868778c17c6172306518eb5416360a3b06c382f1c11ce2ca50b0e82a4c2f021eed050d8bf5452192a8d92468c554561a17230bf1835546219248d8f218778c17c6172306518eb5416360d8718868355415e92b0d868e8790c16c631550fae85c8c104e17e31486c586c6819310d868e8790c77ea240d05b18c5543eba1723041385f8c2c360b551a06c2c9c3df9240d8f218778c17c61723065182d5475aa0af5058d8361a77eb1e431c228869442ca0b1b05f18361c15fa0af49cfac30041a3a0813192a85c8c1946315505f1835f475aa0b1b051d8361c178e08e70b0e82a4c3eda09530f768bf543eba082706138789c2c36091b064d8336c3eb61f7b04838226c3f2a17810fc0830c46daa0a890fb882d541ac20bb105bc821a4576a08f10ff18fad42ff20c050bbb8793c19f20b030f748c6d416312bb5840085f2410520a7705fb833e416060ae9068c8c6d63c1621b5845985a2a7d6b08010ff18c2d43f4a0c1f048f87ddc2bde2f19067c82eb4496b1ee91c5ac7c4c7da2160a985ac7f8c5a6a21350efe82ff410ae1eb704fb8257c3e86))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd151fc84f36e13d61deb0b9982acc2d96086b0f2a8836e1a2a1f9c9fadccd6c709209eb0b9985b2c2eca095499adc5d944a61235b85728f6227ab73c5b04818580c3f3a265b0bd5821ac42b71733055982dac3bd6339a932dc7f8c74b71f9d04358c96e15661deb17454f16e3fc6305b04c1832f43caa2a710b654c16e7f360d150f2a4fe6e2d9609cb0b9982acc13d61f6b19cdce1241985239b86c185e0c71352d9b8fc487fc26b370c01068e87dc419b60adb0b6d8586c12360b1b050d8209c2d360afb0bfd85e043eba0ba516a88370271373a1b0f894a26e12aa33030f2a4826e100209551d8d82904498a17aa9d8dc200412aa1e5514c0829043f3a0d91065e859cc46620cc2988dc28d412a9211b8b9982acc2f5609eb0fb58d9aa743709eb0ef585ccc15660b6b04358ac4268370c01068e8204c3c86178119d9832842e4208030fac82fa42d0a0a9306e9897aa7bd71e4312f54b7ae3c8639eb12f5c9bac2c3939eb8678834743c8615ed0b248902c17d22bf29375c31b415e93aeb856c823643e4208909175c30041a3a1e430bc087d742c7209fd17b582d1416d20d7897b5c35a43d42175904be4edae18020d1d0546832343c7a296b054485b043e6a0c1494b5c204c18a6088504d14f9ae3f3a098306614d9ae1986266b8ff185e0c1b061f13182087e7278d70cf11755830242bb61fdb0b0d8326c138e0ce7048e878744a9608129dd5c31b43fca0c8c99d5c5ac42fd923ab86788599c795635109ad5c3474102617e30ef185ef43f861ed30f714baae18020d1b0b6d85dc43ee21f3119c048aae19c20d909e55c33c412ce0b67058d8326c178e09db0f0e829242ee12f2b8600833c41a3a0813128882c6c16b616db045d87e9c12ce38d30bb887dc43e620a490458821242c621e1d0f608271c1b8e161b048d832ec2f76176704dd82a4c3d3217e915e58df2e3bc60be30bee82e8a579708130b3185b4c3ed216d896e5ce1246b972db30f894972e3dc61de29ce5c300419821631063682f827d970cf10f5d826ec2c36091b0aed82b6c17f60c091665cd54c2ee134cb954087dc249970cf10684822243ee2091d1fa5ca7842db52f4b93a58b54c3bed274b8f7c877e416ed2b4b85b28852c18aa0c3304e58b4445c95254b853687c3415261ed30ef14852e122a364b1a394b92e5b6634729b25cadf418a9264b8400823c42e3209190530877a278970d1d043e87da268970be90bdd87a9c57e5284b848d8786a60971de919e882daa7f170ba30ef14be2e10260c4504b18c02a77171733055985eac47171f6b1ec5c2b0c1986160310914962e46160b569cc5c77a41631298b848d85b9a63171e8516054862e2e6609eb1745c5e0c3e25368b8654827a24d170bad0bc94ea2e3fc60d8b04f587c4c3f0617850b2c4d22e100208f10bc8821442e71308b84138586c164d3f0b847887f8c100a0a389385c79a44c153b0b841a87f543fe9330b95e1827a246170801047885e443f220a709285c7874123a290b84f68908a62170801047885e4410a20d389b05cc9842bb5260b8bec82ba2741708130bb38279c79e5220b9d49827b473612c0b86b68794a68170b1b10054902e102617fb04738c02e56e60ba49005c59ec11f616390f3c4dfce15260d4505d24efce6a221dfa95f9c2b643eb2167d05214f7ce1b1208d317194d7ce3fc60d8b04f5896ca53e70b031b794c7ce13d62a3106614fbce2f7a1f5c9779cd6cc13d536f38561899c412313af384228309255e70d730f384cbce2e6622f38fd98264279e717d305494b3ce11660b729a79c204c19b616db0b0d82c6c2c7617670bfd82524174a15ed15b9c5a1415253373847388dce4fe221e09eb9c23c41b0a29b3195987fc272e70cf1050d8346c2c360b1b0efd887844ce70c8905d24e9ce19e20813064487a146b12161c9639c7c14174934738ff18245418aa16cb04e585ccc156609eb0fb587c4c7767178306614aece11660a4a99d9c3004194217210b6c4b6ce12060ac29ad9c5ccc189525b38f898e6ce3f062ba094d9c7f8c3c22085906c582e2c2e6608b305b5857ac516532b38ff1823cc3de6173304d982dac2fd628b385618fe0444e120b3860085dc43ee21f311c8049cce3c923b3386788204c18920d450bb88336c2db6161b058d85d9c178e21338549829b42c392e33847887f8c1a061f1304f585fac2e6609b3054587bcc3fe208e1068287862606709cb04aa480ce10020b6b0fb5823ac2e660ab304d982ccc11e609cb0b398f34a6ba71f131cb087e7273a7083d0fae4a74e3f82099098e9c7dac156609cb1f814bb4e47e209909b69c7cc43e2209489d69c7e7455a717ab0b9985b2c7e053cd384c088fc469a71e5504108264271a737a11469c2e8c6dc130d3867889444163616db0bb88292418921e1d05d288d4e3f8e0c9b04034b54e2df20dae9aa9c3124174925538fbc85cba72a70d1d066a87ef43da9215391c9830027ca70cf1050d8346c2c360b1b066d8271c17b61f7117118247268a70a9904cc8e14e2c7a08829429c7dc4532221e09029c3004195a1f710bb887874138217b10ba68335247270cc10f6082a625b2708130aed8776c2c36091b0efd8271c2bf60ba50f0e82f4c16893a9386788204c1a3639b1058d87bb417b608e710f089fc418113093840087e9410ca39230f774dc4e5f222d429389c78e41b713b13866d85b6c13b6161b058d8326c104e176705e382d9c538531138400823c4166608f31b09cc00c13012613840082ccc2f56098116a18284472a2339104c84904e15c23813858182c6250271fb30639859cc2e660ab304d985eac13d6090b04758e1247bc72d4304f48dff4198639e38f7487b7463c70abd0fce4878e160e1f0704438586c16361f1b041385d9c178e0d6714e14b38e4ac20d909a71c33f42ca924e3847a87bba71c70ae1058c4a38e11e60af30b9982acc2c16086b16a1827a276c72f7105994ad8e1b2208e1148148d8e15663d638ef58e1225ac71fb3053985ccc2d6609eb06658e1241849) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17090b3687dc415b609db048d8326c2f4e0b671fc54d93e2db61fa704b387dc45a6e1de29127c30041a3a0813068d85b6c3f4e0967128385e043ee21de3042e8314c44ad3b8f84788333c160637fd056182b8416d6173304798a63e3fe223f1048887a427d1f0cf1164782c6c2db61771062482924174a23530b0e4b23e19e217fb05e382e943c92161c9847c33c457c2310f058d85b6c5d561771062482e9417f60807048d8326c2e8e1fc70bb685872621f08130bfd8239c6fe52e0f86788259c16ce0b1b064d85fec13b62cca9e07c3474701e1de3042e82e8a701f0cf112838fe5c16361f710b848e55a6fef1f85117b49fde10260a9315fbc5d9c7d6e1f6691fbc33c42cce096705b38586c16360c9b050d8576c158e0bc704ed87dc42ee21709197bcb25c50a922f7857682b4a79ef0a2313454b3de18021f710bb88b25c58ae2d770b90833627eef0cf1056d85b6c12360b1b04dd82f1c133208890b0e4b5de18020ca10bd8495de19860ad3182482daa62ef0cf10fb8826e43bc616670b0d8286c2bb620b30604489de18020cf1065885ac4181215db05ed8586c16360cdb068d8ab0c2f0127b7867885dc419b6161b0aed85e1c3c8e0c090afa827b4159929b784f682b34121a161c9f5bc586c123609c70b638a152756f0c010678877ec17f617fb0b0d8246c16360a1b0aed85e9c2db609670fb885dc43bc622570bc087cc418120dd1169bc2f44174535378bb88336c2c360a7b0bbd896c2426f1f71131b85dc25c6f20b306e8830224c6f0cf11e4b8a202546f17711af8835e2446f16431d054f0de406e3196961bcfaec173d343784098224c44f93837993087872506f08b105588e25a406f08bd0b5e87af419860b6b0bb587dac11d61733045982acc136608f3061585fcc121616731a6b8200411e2166104b0831d255af081305ed85fec11ce2b5705494d35e47e224d7840087ba43ef20d910b748264418823113047087aa276af2e230b0e4ad5e19e208b10b228302416120ba49aabc7bb4132a1ecc9cabc204c2ff60bc7047382e9477c2161c9b2bc200412aa094104f44a95e3ee22c970bb84895e3fa217d105d14b15e18020cf1060485ec413a21f5b142585e027f2f0d1d066d8276c2c360c9b041382d9c620d2397868e8286c1136161b064d8599c3c4e310698cbc7f8c3f3a17ab0fd585ccc11660b6b0f758330c1aa608629e4bc22c456cd2c978600833c42d6227669c4bcad9c2f0128978600833c4102623e7067a8d85c2f021f310b5883024462f1709058485874174a251785e985fb2722f27e10b0e4a45e13b63017064d82bf416ce0be29b0bc33c410261f710bb887f4413a20c09062482924174a161d140bc594c2ed93017868e8336c13b6161b064d8209c16ce1f5d0b7e82f8a47cf0cf11d898971a5bcf0d1d050d8226c2c360c9b0b338789c6d860be29773c330c6dcf35910fb549b9e12ce2507057e82f8a65cf0c01067885d9c11ce0ce70b0d82c6c19360cdb068d87f6c3ee2177113b3c5e0419622b6784e88302266cf0cf10aed8cdc442c12d67858a879526acf0cf1050d8346c2c360b1b066d82f6c3ee2177105e88e99e19620c089533c7d84126932678400823c43ffe1f910628877c411ae08b7055b826dc2f6e09f117fd824dc7b4e23a716d34ce9e2df20bd691d3ca7ec10ed3da78456821da5b4f25a71ad3c34cc10ed25a799038330c16d6176b0fb585ccc11660ab30b858362c18561f2b06d585eac12d616eb04f58206c2d161feb0bb987e74167a31c715938a21a764f32270f9b4ac9e3fc632270f9b8a89c3e261693043b82f5c102617631f3d8941c3c2a0b1b11bd8239c6b112a279113821da644f0c9506264889e19e23f7b0f0a8f71c15a60d8505eb85d8c46f6250704f682c6c17b617fb05e38239c490d23c79d3982e927b8f1f6d11bd82f5a6b8f16b10bc04971e3ee221e10b8489442638f1fe30bd185af4510e22c713838c21c3e2616931dc348b1e3fc60cf51aa382d4c3f460bd70b3a821dc1a2225070b6b877a416360c45147d85fec174a0ad705028904a6a8f0cf10ff18204c3e26169304818ee1c3f1a087705eb87db44a0e0b1b0bfd87d1c178e08e70b0e82a4c1b5a164505d2828141912179318fd85db2770f1fff0f9b85bb42cea0811068885b5c7d0e0b1b0b6d85dc43d620bd69f43c33c410260bdb0f1d85fec178e08e70549825143dda26a11243c2e9474e60c089443cb81c16ad30878fc6821dc3eda250714f0878724e0f081304a9821dc4a0e0b1b0473887844fe225109283c3474144e09671883c7d7417c617dd0ef14b81e19920cf912c54981e3eba3a078b0d8209a540f0cc90f484c81e480e0ac305b585ccc2f5621229203c5e0c7ff61deb0559821ac42453ffb913887f8a5ff7217b1bfdc7e742f56086b0b9982acc16d61deb16fdcb76c158535fb8ff18264c3d26080c94fdc7be417ad31fb9f7d8208c3bc53efb86788599c12ce0b670b0d82c6c193615db05e38276c2c3a17710b368efc251f70bd706318254c77753f7b9f3d82f5a5ef70ca304188778c3ee20b67064d8276a46f717630f588b5ee3d9a17710f238e5ee2c360cda94bdc332418e1317b94f08587242f70d83182d4f9ee1a3a0dbd0626821a43e6e17630f5885dc419b609db0b0d8326c14f6177b041382d9c1af21f5d0ef18228c2c713bbb8ff187af43f461753062c87cdc2dae1eb1062285dc45322240a90ddc29b43ca53ebb86ab8c2ea5d771deb0f894daee10023f9b1ced8330c12aa1e5505b582c542e6609810bd582b943f3930bb840087f8c7db61dfd05fe87d0c16d61f6b0b9982acc166609cb04aa87954162a2448949dc200447e220330520836425c7709eb0ef585ccc156616cb05b5821ac7877289b06614b0ee16660cb30b9982acc16d63d630561480ee3bd60c6b13354bf6e2d9609cb1fcd85ccc156617ab04f587dac4cd52ddb866187f8c4bb7090317454e76e1666215b06594c76e42461f4290edc345450113edb9ead8fd6c79b638490561883c416d6) (ReplayFast.packedGroup 6 0x81331508358c2d622b4f0bc08286c6ace2de70b0d8336c12761ebb0b3387dc43f521de3068487e4c17325fa120309ac843fc636bb04f485e0c716940618b178ddf4149d5fa185179ac8410020c0106788204c1ac616b105f18778c569e1781057e87e4c14360a2f0b0d9e20419b6093b0f5d826043ee21fa9068482e64169e32ef0b708581416062e70bf50c7de43f9d5ea18409837443ee20cdb056d8586c12360a7b0bb3835ec3c720a930b9185ee2c54364a1379087dc41ba21e2f359094c84f1420c9eb250d2284195e78a1857e88fdcd14325bf05f1522861002214b3c4089122c1430c010bc08bf442f615f218b99834aade430813066d85b6c2c360b1b056385d9c178e327cb590c2004195208a9174054c8610022e631471827a4130224111d5753486180208130bb88336c2db609db0b0d82c6c19360a1b0bc38791c158e176705e382d9c2f020a9306b6858742fda7a2186b19c8843bc60b230afa5c8861ac60b950b665888610021fc904148205c3eae160f04c78283c51020b1b0bfd82e94188a3d730ffb5c0861a3a1f5d157f8209c184e0a270f13835b42c36091b058d8326c19b609c70b6382f6c11361f71197b85dc287830d1d042e99b0455fe0d2306b69170447ee1de2a2e0df8046f421e53104a82b9c2dce1ee70b0d8246c163615db043382b6c426e61010fb859b0619e2081304498e03c13a61ed305d285fec100e0b1b064d85b6c3f8e1f710b8485872a9830c01067883474102624cb18178f94c174a1781165787dc42ee20dd10b8482f442e420ab10b5888784123a0b1b04e38371c16760a270fd38299c2c36091b065d85eec13f609bb34a0821744a0e09d30f715a5061a3a08130fae8db843f5228d30fc982e6411260be91557831f45e5d66418fff85b7c13be1797055b87a3c3cde1fef0bec9e104174a1dfb0bfd8586c163615db0b6d884dc2d5d78418600833c43ffe2b7f04e8837442e120bd1049787e7cb7024f8184138789c2c360c9b066d8226cf9015b81840982dd477fe0893398082cf499025d80bec0ca8dc16895d818600834743ffe4681057e87ef4153e1f793d808797cc302178128c0c2f04910161818f0d85c6c12361f1b04a385b1c108e15f505f6823328d030c010fff82f8cd503166705b38586c19360a1b04ed9f2062f021771055885aba99031fff3a40c2d8c2d5d54818478831cc15e6298ebc40c7f8c1966325b1ced52206100208f1173182604115209e914718242c3fe223f105598244418e60990bd80cab4c3f3a360312088da2ae6030d1d0fae8348ce4027e011bd08794c412a0ae70b7387b9c2c36091b058d8576c10ce0adb1440984062ee22c970f715f8061802166705b38586c19360a1b04338276c2f0217710b5882ac43dc572018600834743ffe25071fcb88e5c3bc60b1b0bb885e041ace1ee70b5882a843e3624d10f298797c110e0c0305ee82b54158631d3054f4effe3ffe263f12ff4cffe15fa0be304be8599c2c360d2692ffc347410260a93157f85d9c11ce085d0b0d82c6c174e28d2957fc300410260a930bb387d9c11ce161b048d82c6c19b60c67068d8a2044a0e17711ae387b8a56ff0d1d040987ffc3ee20cdb0f6d8276c2c361f1b064d8209c2ece088705b38c1fc3cea1775054f8a45c13a60a9314df87d743cfa17bd0b6a4c1fe1026363f054987ffc6b7e0c4504e788efc6ca20a9e91dfc3474522e29bf15a14d6fe3ffe16ae92dfc5e8c603d39bf8b6085852537f0d230b7e85f8a437f1e7d056a4fafe10261fff155f85c8c4c7e0a92955fc5ee46f121e38915fcde7c3ee20cdb056d85b6c2c36091b058d8286c197617870f2382b1c2ece0c3b04dd8329c2ff60bc7171f82e924a7f0b030561899c41631313f858182b0c58be0b34971fc313c4fbd363f8fff898fe2c8a16ae9d1fc347410261e4304cc82a6414a638529a1fcf0ec1585243f85b5823ac2e6609b30479859cc3fe223f111be49f7e10020c01040987ffc10ee16ef061f87f7c3bbe0d570f8f8b2bc3cea1fd9161b82f54771e22ef1f2f82a242c3a395716f78358413c20bd30bf685a4c2f463c370bc085ac465de160305e082654198639db04c085b342ed61ee50afa822cc17ea24f09f2fc33c41a3a1e4306b68222448be3853054c4897e15860d35162fca4c42ed5345f91f88364248bf0cf10409835b411120a9304cc825142fd1379f86a88374417a208770b77830fc3fbe0c4f06ab87c7c2e5e165f05ba85f64753d3e9f8eee822e43cd616b30f254ea7e100208f1110f8588c2c0616e51b0f8b0ec15860b6b0bb585ccc116608f30615824ac1656166b0ff885834181a1ddd05d6827d41b1a0b8d0b548cbbc2cea0b1104c04d87e2c06301f056182414503e3cf6910fcf0dc603e090504818f3dc1586281f98c087faa603f08f10ff18cbbc19860b6b0b99823cc13d6081b0ff88dfdc3e252def8ff185fec178e395705d2858742d260d850fb68cbbc4ddf0cc312bb8dac416d532ef91cd87f8a45df0c01040987dc419b60adb0b6d8586c12360b1b050d8266c19760ac70bb3830ec2ff60bc70bf482e94128a0b5906ac82a4c1ada34370544827842f0209950b5887a8254df0cf1058482a143ee20be9066d8586c1975386f98698eb3a50df081305e38239c63c2161c97d7c204c5c1e3e8f18478214c3bc533af8f7e82f8a475f0cf1040985874191217090b36835b4174a3f7705d182a4c2f52164513894eabe47e2209a9557c300415620ca1066c82d12595f0813066d85b6c6c82161b058d82f4c2ece23729797c300419e20d1d040987dc42ee209d106e885c2417a21781048e88784156209c7058d8586c11b61fa704b38941c2bb617bb04fd82f8c781e0bbd167b8224c1689302f867885fec100e0b1b064d85b6c3f8e34ca95e7c30045d9e251111d582c6c16b616db112787dc462ee0d811e35858c25d9f0cf105848322450a53acf86788204c1812251111d58576c55220b1b0ef18586c2db60b4704e387dc4123a08530f8685db2569f0cf11b2782c6c72ae)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e6305f18778c2fba1f5d1d5b87ef4174a0bd3266485e042d622d7aa664c786c2e363567048d87c6c128e08471d225a3261a3a735134a482f8c3bc617dd3da487d72be930c010b3382d9c2c360c9b050d8276c49017b49868e87ffc99c20be33d8887ef49a92161b066d85dc43d6216aea6a4c3004143617870f2385e042bea16b10b665a5261a3a0d633f009c1243eb9614984138289c3c4e161b058d8326c19b60bdb044d8a95a8c930c010fff8797cd312735132249aa043ffe4ce13d8887e7c1b9a0a9f057e9d20417c564498600834743ffe6049382493e043eb970498691917043bc560498600834743ffe16670f338359cfc02161b048d87c6c7f2e2397041385b9c110e1f710bb885e043eba24d105e882a841a461f9f0f298373417ba0ad5054f5a626180208130fff8224cd5027b0906008347410261fff278487dc42ee20dd105e887e7c1b9a0a9f2c4485bf417c617e304e98258c3c7a0ba5305085fec15420b1b0f8382b52b1130d1d040987d74104e161b0efd82e9c174a0ba304e98778a9e1308130b6d8fe5c163609d31e085ec261a3a085d0b318eadc6c7e0ba4a984c300419e21fff0b84822243ee20cdb056d85b6c13b6161b048d82c6c19360a1b053d85e1c3c8e0827043385d9c13760d7b0bfd82d9c2f020ba505e09c8243cbe363f35b85c8261a3a08130fff85ac4ffe20a9304298294cf4422abf0bf187d74125e29bf041e87de4153e0b990bba963442e9d7ff1868e8204c13a60bd31fcb82f8c3f7a1ecca3f8c347410261f8104e887dc419b60adb0b6d8276c2c36091b058d8326c2f0e1e4704138219c2ece169b061d85fec16ce0ba53a7890bc415124af1042982a4c13a60bd31fcb82f8c3f7a08cd0486857d295e30d1d0bf193384aae21f5ca178c7ffc1ac209e10ba787dd4e1e174f18fff8797cdee20a8906b0827842e9e09753878c2c0c158637fd05b585ccc62261690b7b8c204c3ffe6b7104e982514522e09cf1f2882a7ad6e308130fff82a4c16da08530fcf8778c99c20dcd0f7188efc153d5571841e8bd22cae30d1d0409919443cea627104e887dc419b60adb0b6d8276c2c36091b058d8326c158e08270bb3830ec2dce0d8705e382d9c9f226d90b138c204c87824db1044999b042cc63ab715a782e941ba2094505e987dc419b60adb0b6d8276c2c36091b058d8326c19760a7b0bb3834ec13760d7b065385e9c178e395705b385fa4557e096d1f2f88e44475d4db1b9a885a4c1ada17d93b58516c61a820db305d985ccc116608f304398d17ac3630d1d0bb893484bd632607066d5bac63c5e0dcd0b175dac6e0420801047887f8c10260b3d269091c4447ee1e3126709ec443f2617233698974c410ca0a65044b828dc175e0c1f048f925443bde0afd05f185e8ce662173305b58330c2f061f130af585fac116609b3045587bcc866173318478823cc3e5643318ff8833b414995d31aee8964c2da630c0106b185ac417c61781057e9db44b5a15931b8988267c15fa7de0b898d78c4bca20afd05f19f8c616c60bd6af18de8c48c62086f057e82f8c16c61f2ea318d6f44c8617a3186008215c55e20d2f05b587dac3ef217330559953441666090b0bc082f04c2a164318400823c43fc67bd10530859842d2e0997057e8e86c49460be30f8987a4465de08ed0bd1823144aed7bd1baa896b42b7a30c01067a9db442d2e169f051785e043ef25180aee8c300410aa5ad13b6885e0417820ab10b589fa84bca244d1236895b44dda20dcd04cb922043c5d6ed18f4b922042c5d76d1afa8833c2ada30a5f06e68357a8da30c6f06e6829bab5a30c010f2182bd4130e0b870b0d87c6c14360ac70be385e046756161caa68c286c7d6e1e1aa268c257c1b9a085eac68c2c0c10020ac3161d87dac13020ab30b948aac2bea30a1b068d8586c16360cdb060385a1c150e1f71050a834245bf97351840982a4cf1c208e72f5082c6c51016d518b0d8261c15e97551857e9a282aaa3080104c09854479e20b2f069787e7292a31eef0af7837343bdd6151840082604115209e8af28c24dc166e0dcd0f9b5d946457e66410bec9c9428ca3302f2a6082e9413a22caf0fb85c946fd2209d10fb88336c15b616db04ed8586c12360b1b064d82b1c104e1767061d85b9c2ff60d8705e382d9c174a2caf3ec893e461026089333608598c72ae291704b68790c15e94b918400823c414c20961189f8585afb230d1d04099b64615260d6d32c89e6443eb9659186918de843ca579919a1b8358c522e2a44a4c8c347416c60be3043e835e283231723043c5fa4619e208132a60879d487826f11044999b042cc63ab715a782e941ba2164504a287dc419b60adb0b6d8586c12360b1b065d829ec1a7609bb06bd8329c72ae17e90f1c8222412da3a3f1f115bc46e0420b3d2690878c4d62247118bc798882f6230b2306519e382d6230801047887f8cf7c20c810530859843cc217f1042b8595c8c221697057e88fdc17c63a1b125185e8c16c60d630f4897a84132e08c53c7085a4c65de52e10f895184618020cf104099ff842d621eb1197385e04bd420a93050d8245c2c360cdb049d87aec2cce1f710fd4933841a121f9305cc8585c2c0a42e0bff0c265c47ee4ce1048a8ad2c3d2e166d059189fdaf7c31fe33f708270c1b8679e104cf82bf447ee7de185f182d8c135d6de18fd98582c13d208a9155085d2446f979e1a4f08357cd3c31eb104d752786122a0c4d0f9585ccc2d961e54bf70c204cf5c228810f5882c6c3d8e0bc704738c9f2f5c35ea13c7085a4c3d5e0bd7317054b8611da2576b170c7cbcf9c142e185948a7caf9c308af22705738611660b2b06065338665c20d1cba70c5e042c3a3261050d51386fd4260e0bc70c204c4bfe0a9305e885d9c72f61f70b070c300419e20813373082f042f0260a1050d8d59c1ac6161b12ff8b79c19b6093b0f5d8599c3ee21fa90ef1835441a1208230fc982e64bcc2089f051782d3c1652160505818c07c786e16e51f4f5798665de36bab730c300419e2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8130b0e8e55c17a66591384c8d71cc3617905847887f8c3bfa0bfd0b898215c3d6e1f4305b5823ac2e6609b30479958162ce6660591be87fc28c0b0cf104098209c184e61490b0d8246c19b61dfb04e385b1c462e1f70a602c7adc13ae348b177989102880b0cf535fc8209c184e0a270f138586c12360b1b064d8336c3bf60b4704e385b1c17b6089b0fb88a25c2ee16bf9a17c8336c15b616db0f6d8276c522e161b048d82c6c3e360c9b056385d9c18760a070bfd82f1c110e0b67377c82e94d4f209d1237c5bbe619e20813064487a147012161ca37cc33c41026170905848587472ae1ed334a48d0da85f30cf1068e87dc42ee209d10b8482f44161243c10fae82bf4bef2161b060382c1c2cce161510df82f8abef30c0104098286c2bb60ac7164b85e0419420aa121bc858742fda0dd30f698cffa86f30dc705e38246c16360a070f838585415a965799767919428af31fff0b6f8277c2f2e0ab70f47879bc3fde1ddf1c24827ac3bd6173305598582c1966086b2c3c9aee4125d6a7986008347410260a2504e982a4c537e1f5d2670879f415fa0b23042982b54737e0a88ac3cc3744110a1f71066d82b6c2db609db0b0d8246c16360c9b053d85d9c1af617fb05b38fafc17496bb9b0a887ba42cd209e9065487e7287730cf1040995b64144a0b09064482a143d0a1f09153787dc419b60adb0b6d87b6c13b6161b048d82c6c3e360c9b0b2d85eec190e178705638209c2ece09e70f438291c1b0e0bc7044382d9c15264a390fec82dd410261fff305c9dce43cde16ef0b0e87b4c522d60b9840987ffc13be161d0f698a45c187d77398ff18204c9272161d0fb687b4c1ba64839148b9a264aa720c4f3a9c877f42ffa238106e75d4e610ee4698aa9cc200411e209610b0b8785c16062380a49cc7ffc1baa7e390eef584e61956211b05555f8e61a3a1e43148b8598c3eba37a10b7e85f8c3c7a0ab50b7a87b5294731fff381c8e9cc2f2e0ab70f3785d3c153e0bd90bba87ffcb79208f1241c87a0c487e0cc2a41ccebac180170398fff877d4bdb216df04ef879bc3cbe174f054f82f642eea0d1d0fff937641b9a1ddf0fcf82a343e461f5d0b3182f8c3bda3190a6ecc7ffc3bbe0d1d0ef682454c3b20a8d0f9187d746322166305f1587663ffe2b4b0fcf5fb663fba17e2af6cd3b645d9d6ed99be5834729db31e4305ea82bd2adb3765126e492a64be5270d92c6c82f442cda1f7114298336c15b6161b048d85e1c18760a07052385e9c3bea3b6aac6cc2d7c173e0dcd0b2f5c36610ee1fdf06ab85bbc187e0c4f0f8f82dd43fb20cf121ac85c243ee20cdb0b6d8586c163617670bfd97e6286b30cf1068e8204c3c864859067a95164df320ba50efd82fec2ff608070b0d8246c16360c9b0bad8576c197617bb0563826ec194e16db0fe3884dc3ee217710b0e85ec41a1217ed06e98224c676646990bf48d14aa8b308130bb38afdc2c361dfb04e38e45a90b3302f048e82e94138e161b0bb39be62bf330ba537ccd4e643ee209d106d78204c51021645058d82a4c3d8e0bc71a1b54e6619e20813066d82b6c2db62caf0b0d8246c16360cf5065d82b1c13760ca705e38d0dc1526395704a2836b4111217e91d1f92e4410ee66998fef91a662f9e0ccf06888e184e9314a9984c698524bcd24429304c50a662ff667c9058d827442db61f70ba4cc8fc416060ae1244c512663fc61f1318988c7cad1333bb10b67522666ffa1e90b84ccb2bc1ada2a44b04cc204c3c861771066d82b6c2db61edb0b0d8246c16361f1b050d8266c2cb6173b065d85eec14f6177b04fd85e1c3c8e1ea70433830ec1a760d7b05038291c2f4e16e70bfd8361c178e088705d283614be522caf0f3a9c7a484320a933ed4835b413a20a890af09506415e9421984098224c17a639570566859b42be9541986008347410260a933ed4835b41b0209d1044882a242d8209e1056082fa487d216cd3fe482b542bea1f5d0f46821f4177a1ea3066c858e4fb0143e9868e8790c3d2a1f5d05219a7a4168a176906bc858e42d460878b4f4c31143ed20cd8b8f4c30041a3a08130f2185e8c13a60a930b49835b42c3a1f6d0f2682d34b9d209d10544857842d820af5056a9ff247de55ce9860085e04a9d208553334553a63fc641690b7787f7c187e736906e89dda41b461e53060185f6496d20ac310c582daaeed30d1d042e82b8c188a17cf06ec8210c96d326ef0ff15cda61a3a0a893a14955a410ba0ae30622829e415221ea0aab4c34743c861f5d0671878e42f520db9057a8368c116a1e52a0b4c2f4476d57e6991f887a42bcd3176719738586c2d625669866d85dc2ccd30d6d37d49c9a42ee20adb14c5909a2e4d30c010b5887d34e9c1426986008347419b60adb0f6d8b2bc2c36091b0f8d833d414360a07044385e04132a7fc90fae858542f7a0ad4b7d4c7ffc17ea0bd1061687dc450a60aab056d879d41566091b061d82a241ac27728bed4c300410261fff221485dc419b60adb0b6d87b6c2c36091b058d87c6c1436099b065d85eec14f6177b04fd8321c1a4e1ea70bb3830ec1af60a070f438291c2f4e16e706c382f1c3e4e1781054997ca41ada7b29042a826549a920bf505e8830b415120aab06b082accde515f298fff8777ade532caf0f3a9dca610ee16ef06ab87f64a9017b29868e8790c1ada2caf0b0e954a415120bd126a482e543eba24d12be482bd2aa530c010678834743c860d093a1482fa4d4524d4905ca822842d421f5d052183364168a2a370b1c85a8c3ca6163d043c5a8a676d6164d361488bac3d461e8d0f29832d418296c29926882a8c3d1974298f218778415e964298ef287d7288531eb106d75e0a610021fe3043283194175e0c1f048f8ba2c3f697fc9868e8934415aa17dd05ee8c62aaf93170316fe59f2618021dfb114085feab79316df04ef85e5c156e1e8f0f3787fbc139e0a9f06ec8f9429b930c01068e8204c3ffe65710b6f8277c2f2e0ab70f47879bc3fde17d923f894c248c9261492fa49a3241126) (ReplayFast.packedGroup 6 0xa490624821249f6a7b350b0e8271c1b8e161b048d8286c197617bb0f5382bec41660be90fac8261415b2167d04498290a9f6b0d1d04098790c174a308f0efd8224c2c360cbb1a255ced618020cf1068e8204c3c860c090aed8776c17b617db0fed8586c12360b1b0f8d8326c1ab6093b04bd877ec168e09c70f2d87d6c3f7615fb0b638269c2cf616bb067382fa4916a0ba50622825148e2a17b10549858741b02172115578214c5d220a43042e85ea2916b081305129999490722d890b0e5fcd63fb21f1f062795a54144a7e350b778355ccd317b35a0ca9999441663b0105a35ccd6102608313a9a8baaca26a0b1b0b2985bec130975358678830242bb61ddb0b0d8246c19f609c70b639a652a26b0cf105248c5ec5d557e35867887c142d0a48d50fe89df54d46a0c09175582c6c50dd6a358600834742bb60bdb0bed8586c16361f1b0fcd824ec3d760b0706238229c174e0d1b0fc385aec2f021df50bf482a84df4a0ad5044685f74134577d58600833c410261fed0b8697b54181215db0eed82f6c3fb6161b048d82c6c19360b0704d38319c2bce0d1b14408339c2f020a9305509935415aa17d318c885b8abdab0c01068e822c43e622eab0bc082c6c14361e1b06d38779c4816161b048d82c1c18ce64d50be985b8c3cfa3191056a593561a3a1e430b218c64414fa0ad4a46ac300419e20d1d0f219e554ccca0b470ba387d1c118e161b048d82c6c3e3615db065d8781c2e0e0b5b052d82eec2d4e0c090bf4858c473961f310f6082704b8a979558600833c41a3a1e432a2a829243e62286f0b0e82c6c138e0dc7068d8341c3e0e161b048d85e04197609bb0653833043d8209c10bf4971563d320883042e82f74b8c954558600833c41a3a08130f21830244fee15db0eed82f6c2fb6161b048d82c6c3e360d5b0f5d8271c114e1f5b0f9d87dec2cf616bb0b18858742c7217e906c0833043d821ed30bd887a643cf20883042e85da2d32b081304188261411260a6d142a5065610261653333282614198e0c9b0f7d55a5619e23ecb3a4a82e943bf60bfb0b0d8246c2bb60cbb042d8329c181217e92b8a8fa3ae92b0cf10624830242bb61ddb0bed8586c12361f1b0fcd8271c114e16c70b5d85fa48e2a161d2b8ac5bbc1aae7b14a38ac945c10257b158fef99692b62b0cf1066d82b6c2db61edb0b0d8246c16361f1b050d8596c2bb6163b0b9d832ec2f760a7b0bbd8781c2f0e1e47041387a9c10ce176704f385a6c10b60d3b04dd835ec15f60a470ba38249c194e17a70bfd82f1c110e0c092a0a8313c1aae48e4aa0ac300410260cb104f685874b9ca4f6505368eccc1526336738f28db4c2f021fd105f298f946b361fe10f8287c64a7ca7de534f28a6daa7cb08e31a9b58f9663221e95056a5f7961a3a08130fae8d66c1b521f19064c834f41aaa1ecd34f2c7da42da608d8b8f2c30041a3a17e90648836046aae099505f087d8c11c60ccd0fae878e4121a0d0d0f0682b54107a0bdd0fdc87a6413095ce58409857d44f6e66650bb683334174a08930f4a9a396148a0ae2a472c77d43fb25f64a872c791473d60ba53fb2d99942c395f658f8f87f7caec94f659847829b47d1d576586008347410267ba5051285bbcdcca16530ff699994152641650f988db4c129217e9234c822843e0a6fa5056a858e463226c650fae85f742d194165860085e043fa24664b732c587450de39eb0b4291a62cccb281704095199617ca168d31328268c3e0a1eb90ff083702c4cb0d1d042e85f74b8cb1f95056a5b19618021e430b428902c69e6286f0af687c4411421f210b8682b542cf231910b71888dabf4b0ae1129f5be963c860be50ef282f8411061fa90f4c5ee961026308f05d28fa3c148a1e45052985fa4db4a1f2f234c5b69618023a3f0b4c82b0417c165a5bcd28854c8d3179a585f08e8fc8d3169a58478833c43fc60809050490ee410660c33066287b14178a1fc50412825d48af264a5043b85bbc187e1fdf06ab87c4c13d617eb0b99826cc3f661ef3330259296caf2440523029e414ed8a79c5279297c94ae4a165733a28267abe4b081733a285c3a9e4b089733a287bbaae4b08f10678834743fc670250517821bc2d2e1f1304f5877ac2fd617330559826cc2c160c4b06598212c10d61ef30ff895894104668c50fb88274417a20b09044f90f042c466c24ab12c33c41a3a7425064f979a48532488506a882744161208b921e0832a4d84b1f5d059e87e72e84b0801067689b44d04a09810b20827a2d04b173105889b212e04b0801047887f8c3ffe674505308598412c217f10af887c4c13d615eb0ef585ccc11660ab30be5828ac1756086b2ae2829d418ea09150b76557161b06094313b087e72f38b0801054085a04176e244104eb827ac3bd6173305598312c10d652c4bb62c37443ee20cdb0b6d9a3142c360b1b0bb38361ce68952c58678834746216348b0411827743f3a0b3d0fae9a3143ee209d1058490f02d18b0cdb056d85b6c13b6161b048d82c6c193617670b7382f1c16ce4344b3a2d8614f28a1f710b6d9ad1616364b4586c393b62e68b0813044285c8c86094345868e8204c99c21de30fae9bbe46f424f0918c582a4af28b08f10678834743fc60d5104e8837442e120bd1058490f043eba0b3d36c29d114100a160f05d7820bc18de0a6f23689f1142c463ad2be22c5ce4149608b30f658fc0ae88b1fe304099b6143e2609eb0ef585ccc15660c4b0425821ac8f0a638504118db8499c20b1b1cab8224c47ed47858607830bc3c5e162f375887e7411ca214ab1c2c2004117217390be48fc2adb0b1fe30f618370c17860b2f052f95b442e72094b04d985cac16ca0c0cb0c2c33c41a3a08132f3490a64910a09d106e885c2417a20b0921e097d243eba0d6326708ad3c3f2608933698986c2d90b08f10ff187c4c2bd617eb0459826cc3be61ef316cd5221610261f71066d82b6c2db609db0b0d8246c16360c9b050d830ec2dce0d8705e382d9c74e60ba53e82835b4860b4f9105495f4161802))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eb113db57d76137a1ebd1fbd53d76163a08dd29ae82cdc2dca1603060687d0c13ba0843138554d768cba515d069c8275c10622f7b0fb88336c13b6161b064d82f5c104e0b6718aa88efc5619515d8694832a43e5209d7056b820c419461f050fb88f8a410f1465d84f4834a42bba0ca90f948255413ae0ad7049b820c419461f0539568bfc410f1545da1f682cdcd63a789d300e82c6c1a36579d1c24925b410ee1deb0efc82acc10d64e9d0fce55e76474e7d9cb3cec3474c39a6b9d321487b52d73b0c011ca99873417ca16d521cec36542f017d9d843b92a748fda093706ba93a743f3a17ab0fd585ccc1166160b05b58302c3dd20ac306618240c62621e68a74ec23746dc2082306518275c19521f3926ba827a2953b0b570b38835cc3ee617330b5985eac1a161f9d04f48237419523c611b705e2761a920dc905528f50416ae258b05ed835cc16361733198585eac3f3a08dd06548275c10ee0ca31b705ac76167a7e1d06a483724154a3d4112c582f6c1ae61f73058d85ccc2d660877128387cac1a1617a3247687ba43e6e09bd06265f8761a3a7bed300e82c6c1a360a2704b387d74474e741d043b91fb4126e62ed0b998582c16d64c1cae0ec7dc417a23c6aa60ec35d4a5d9741d85ab9a0742ce20d730b9998bb410ed681d849b821dc3e46501db0e685f8ac03b0cf1040982f6c178e08e710f08787414da166d23e651fb6e55a536cbdf6ce12492da08770af5877e4116608ab30f650fb6d75a6c6d34b69bbb4709208770af5877ac3bf208b30559822ac10d61f9d059e987b6fdda6dcd0f9b5fbb619e24ced04095bbb6ceda33a7287682cf4deda0d75043b98bb4d5db17330b0582daca5db3e630f7458bb619e208130f959c3b43e6e4ceda4768941c16360bdb05e38239c43c2290b0f0e523b62ec60bd6b876c5c54d6d950ed8fce85eac2e6616cb2bb69bdb6126e72ad1391821daaedb0d75248659db696da736d049b835d45ff56b6dbae68313296db1df9043b5cdb610ee536d86788ec4c43c67a2d0fb885dc416360bdb05e3887843c3a1709052483022d2db616d05ab525b6104a75ad1c24545b677a209eab0b6c59c41ae60b730bb987dcc2e6608b3055985acc2f5609eb059587dac1a161f9d1c2487ba4157a17431d858330ad8db0d4906e482a947a82258b05ed835cc3ee60b1b0b9985acc3e5617ab068587e743dd20b3d0f5e82f5c137a087706268941c2ec61f36b5d6c2374a55a1f373f168882c2dca65ad04128e124f79a75ad84f58ef444b1565ad843b964b42ce20b570efc98f34165608b30f0585dac13d20ca90f6e8275c15861775049b8ec4ce55a1f710bb88374444ed72adb79683002a55b7e2d0b7283004b25a167105ab9ef3410ee1df93b9698f34165608b30f0585dac13d21edd056185dd4126e27233796c26841b421780bb96c77e4c79a0b2b04598782c2ed609e9065487b7413ae0ac32e96823d4126d5d2d9d898878c3ee26a2d06e882c6c47560a2732e6564b616e61f73045985acc16560d0b13e883032fc5b0d4906e482d5c4b16330b05b98577413ba5ce0bd16c289c12ce65ccb516c2f1c43c21e1d06d687db43fea0d2b059585ccc11661f2b0bb58580c3f1a17430b5a82b0ad05b0cf104098209c144e161b058d8271c17b608e710f087874af9b096d0f3691f3663c20c08bde6ce12410ee09eb0efc85ccc1a5663cd8ffa830341b5a082317f05b736192a32273ae6c5e8c610d55cd9dc48cd0acb9b0d1d30e689b9c2fc616d50f6a879f43c7a1f5cb0e6cdb0c1a3941cd868e8204c16c609632766c7d741a460a92ab66c3344130166cd8664879c28d9b0cfd06575eb3610262faf0bb68224c10a64b4ca966c33c447562511058d8346c16b616db053387dc42ee23c6b24a68300419e2081315e794d34196220b30458829242c621e1d06608371c12360afb39a68224c18a64b4da67087b8ae69b2f2b04c254d3619e2081306048576c3bb6161b048d8271c2d8e1e1d0fa687b4c2fd9594dba0682dd4a299494d85d28c34c77e5514d8678821dc2dde0c3f0fef8313c1aae1f1f05cf97134be1a624d06048576c2c360cdb221485dc2c49b0cb10bb89c43419b55c4d85af95134b1b217d9161b5513618020cf13e4699a34181215db0eed82f6c2fb61fdb0b0d8246c16361f1b064d8336c3bf6098704e387d6c3f760d1b0b5d8339c3ee2177105d287f445102178116bb82f042e4217d930c685f3c6f621f65048a8210c7f361654b0c6c204c67661f5905f485a141526341b06e987872cd1b2eab058d82aec10f60d8705e38369c4a221fd916f58c342f91b0cf11399833c4181215db0eed87f6c2c36091b064d8271c2d8e0ce720469d5d461a1408d86ec9d5d42f9d5f0d86788d59c9a1a0cdb0b6d8586c163615db06c382f1c4a220c0904f68f7aac61b0d83068a859d2fa1b0ac306618240c65dd4d0d93c083002ea1b471505d25543650de0c851f47514366cae1ee904c0828843ca9490d85b282552e21b161b06788576c2c760c09060083474196209ed0bb889edc19b6161b0f0385e1c3c8e08670afa833343cfa6c0d045085e52d81b094913509a392e81b0877061f92fd44a220b1b068d8236c2db60d070f8387dc42ee24b7506008360413823953066a87e5419621eb1164b8d82c40a54bf58f3a833d4b62a1f710bb88354488527f352aba9ddd493ea79f506d7517d665de52e0bcfac33c411620c4511e8527d6140a0a250f8285a142fb20cf1068e8204c4aa673750b77836bc11622ad7060482c6c2bb61ddb05138586c12366f750b6385fb43da6200b0434825a43eba08dd0fef87c7cfeea2ee706c187e745ee217aabfbace1245ee209eab7bac2d1c138e7f64bbbac7f448eea08b106d751dd619e20c0905ed82c6c96eb288106d75cdd6100217c90fe4830a4181e260b069c935d657661e0ababad99d41025557586788204cf4ea733527b2830242bb61ddb0fed8586c12360c9b0efd8271c2d8e0ce705d2999d6128a471510995e9d619e20d1d04098790ce76a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb312b665db8e5a860b290bd5821ac2e660ab3054582dac1116264b04218230a85c70a8505d25f38e100208f10b308258414e974e386788204c3d0a0c8913b85e38e2fb20a0f3ed1831143fed70e38be28f344506a0cc2a071c33f43ddd7f63856882832bec70c0d04b88b3cc165577638409859b4123a09c706e38586c123617670b7382a4c3d0a0b2332c88db82bac7337304095b58e19e208130604858c43fb60c9b067382a4c16460a6d04465c58e2cce0b670b0d8326c143615db04ed8a95a9cc75e6910805d98ecd861e4512055998e2cf60b7b0f1c82ee2b4c70c8529315a98e11e654a30b999860aa4c70d1d040998524bcd22277054985dc42e460cdb056d8276c2c36091b064d829ec1af60b670f1c85f8c99c239d305dc5be8e100208f1043283194146e1783066182dac2e6608f3061587fc415da1fb4a1d1c33d4a6d97da39fc08a8c495456da3b2d187dc29b470ae105818897aab470d330f8f5968e5c6e0cf0a2d1c33c45d560bd106045a68e2ce624a304d98260c11d60cc2a0d1c20043dd25ea394e9879a2dd470c453cfa82e942ee229910bfd51a8ec03a0b1b0b6d8259cb8394aa3840087f24105235f2b151c5f243f920ae8be51c7ffc2caa1e5505b2828b2e94708ed24515528e11e60af30b9982acc16d6086b1f355228e13061fa312bb5428e2ec62506b051c200411e21fe3054085a042f221f910428831443be208d70b1b87804160216f13a918354c19861f6b05598c65c12164502ba91ceecc16d61f6b0b9982acc3e5617ab0bb98242c13961f9d059e9388c16ae6e238664821c29c471fb1231197a0ccc4751dd043b5188e17ae682304eb9108c10ee1763128382c6c13d21ee9053482ca42dae0ad70622820e4481544238f9b823b4192a0a4cb411c204c1272087726e18cc0484860b1b05ed8239c3dce5583054985dc4190a0cdb04ed8fe5c2c360c9b0bb18209c16ce23bf32c8829b4bca14dc3a46187cdce98609372f2885c5410620ca30526859543eda0d65296182dc4116266c3058d9db0e3f0e1647266159b0e19e2081305ed82f1c11ce0c0913f885872a5870cdb056d8586c1236178705239330e3bea168cba61d93f4e55a08a30b7e9e30e143617e30b0d8599a91870c01067887ac42ec63f9711cb8941c16e20b1b06e885f4417b61e3b060485e04148a09ed39a1c78841291534386788e7c443c209ed06b683022da870b1d046e85f6410ee5c4329218275c195254bd0b998202c13d65a4312209d90c3e720a4b04599590aec870add19885590e3c16176b13058fe043cd15a439820824142ed62bb328c15490e12720bd72121c347490860812ae21c347410261ec51c24827ac2e660c4b28c18275c17ae484399809fbf416360bdb04739560c2ee20cdb04ed8586c193617870f238209c16ce15f50fae9338416c61723148b82f8c15265e510fde87bb4199955838678822c415620c0934d2822143c4a35fcb8c1c20e458e55183bf41834e2c3070b6b1bc05060e2fb25e82bf41c27742e715e83be4182d5cb406468304d29dff464cd4683b70194a0c3f3a17ab0b99835ccd4055283867c8360c59e20cc2be41de40cdc065cfd328187de410ee09d705eb8cc04163608e7278182cf4d47a17330f959a4f42f4617631d9353c0e3fc608130fce85eac10d617330559834ac16d61deb066182b0c2f061f130b498d7ec15260b3704b18bdeaca0770fd043b5140e3d7a1ee8bc81c84042ece08e706738586c16360c9b066d87f6c426e0bd6b701c2c7411ba4402bb01c210c1a221e58b301c2d5cd40672032d01c2f1492d96a038638837142ce1720386b985dcc3ee61733055985acc2f561f6b06e58d0faa8070cf12be68204a88075ffd0f3a9517419f20b5705eb821dc1aea0937327e94db2bffb5cfd3bfe9eff410ed77fd85ab833e42ce223511bc05eff6d9fa70fd0fa287de413ae0bd72b7e824dc74361603056185dac11660b2b3f7e82cdc2dca427d0ffa85e8c2ec60bad0f9b917d448817efd868e820c45ef61f7105b197ac2adfb16030bb282b0c3ed60ab304e583154122a1f370bb1985f45ef60b36ae7ec2f14b0796cfd85eb993f4126e54fd8bb28b4c2c9fb0d1d39568226c5bce0c9b05b18b48ae1fb753d1bfd82374f77a0b3720be8de0416d6176b0fb585ccc11660ab30405827ac1656090b0b7287fd4181a0dad05d68208c13ba244119778db844c160b1b05e3858743eda25770bc2879a2c2fb08e504aa505f63fc617a3213e824dc11ca527d066182b0c60820d53056e87c4c181a5f2104f5549f63ed60ab31819509f619e2291713738b79c2ee21f71058d8e86c2c0616e505ed87b1c178e0ac3164b85dac11660b2b0ffa836b4175a161d12208292412a617ecbdded45741a3a1fe32d5e8e86c2c060ac305b585dac2e6608b30f958292ced7a17a33f1887d74104e61490b0d87cdc19b6084d0fb8823b410621f1318b08275aed7b0c0106788a45c4dce2de72e1e56af6126e58bd3c5e8bdec13ae54bd0b99827ac4d620cc3182085e0c488154bd862582dac61061f38bc5ec5e8c817958bd8f95822ac2e6608b305b5857ac5bf540bda79e8358c3e6e0915062653cf61a3a1e430fae8209cc292161b0f9b8336c138e0b270b33821343ee21efd0fb685f8c3e1a161cba9ec2cf4163a6a3d0b9987cacd3ba693d86788941c472e3f97058d85dc43ee20bdb05e38b25c3e6e0c950fc682f5c3eda08b11dab5a8f616d6320706615c8f6472e0c0106788941c7f2e5c3d858d85dc43ee20bdb05e887f44887b0c090f9885e02b07b0833061987b147092496d043b827ac2bd61deb0fd885ccc11660ab305f98582c189616cb069582dac19d60c0b0455835ac10d64f5d0fce82cf4a3ba71dd05fa8788c980a2f7b34eec5e8c91da3b26b8eed9b74166d51dd8f74826f43d7a1e550626824dc3e6e72ad24768b79acdbb0cf110ed824dc1b061f43058182b5cbeba260b19d087aa417ae16d7049c83114107269a5206e87cdc644e17a313738d4dc163608b11cc85037691da) (ReplayFast.packedGroup 6 0xac2b765c7be4141d4ecbad6587f14709209eb0b998582c2dd15acb8ff185f642dd2160b048585ccc156609eb0fb5985cad9971fff23a582adc3cde60cb0bb2825542d96173304f58e1242fb254fcb065d7d2c2fb246f33cf957d2e10660c330fe29be2aee971ea90b7455d2e19b61fdb20c551d2e2fb26b4abda5c2eb418461792b5a5c200411e2564b05c885e443f220bf10bf38235c106e1637045b826dc2f6e1e01330187ec41b925e4b0fe982f1410ee1df934855792ea9fa2ffab725c34546ff54e4b8f628c0247091564ba4c582004178a082531c59604c3f3a484b0b658272c179617330559826cc16660c73058587ba413d2166904c09a12e18820d90a425c200412aa1e550fb282254137a3b6304c05be2e10021fe30f89947cc13d61deb0b9982acc2d96086b04aa9fc2c3ca9638b8bb282004a9fa0955041285b2c13961733055982ccc18e6598b86c88a20c1321498bbcf985b2c771609cab0c5c7f64cc05418b8b969f9cafd171e7104b89ba2e100208f10ba88234463a1668b853682c8c3d197a8b867882f6c1576087b0bfd87d1c3d8e0bc706d39e22ca9164c8b86048791473d5548b867882024150a750cbc45c204cecc6161d04498251485c6176cb045c361c15ea601cbf85c7d943f3a089504c053c2e10021fd928f994c2c8de64e0b04aa879543eca082104c054c2e104a384904f585fac2e6609b30fd985b2c3de60d910f2a833843ec238e0b485c200411e217910fc88214418a20b01390582d5adc1716030eee5382e981623f1047982bcc2e660ab30b6582dac10d6343eb905c21dc155a6e032e7e9c2cc5c76090328c95302edae60990ba05c33c410260c6d32f15102e13b61f70bc05c2004c7e675f30b998582c16d60cc319688360c3f3a1fab0635822cc13660c0b0f59825543caa0b1525f9c26043cd209410b7458fcebbe643f3bc408280c58755df384008255446b61e54baf9c30ac2f5671730fce517ce956641f2bcf9c200412aa1e550bb287d94d9e551f3961d8240cbde541f3a6599604c3f395ef38ff1832cc474639db05598260c5d7546f38ff185b2c13963f9b0b9982acc2f5609eb0fb59f3ce1586160331b95b3ce162a64f2a679c29d415da1f12aa79da694b29964f3868a8ba0289e71fe30615827ac3e260aed0bc1829d2a1e7080104788220419020a610b308798412c217f10b00834042fb27672adb9c7bb4128a1e630be95cdce15661f6b3e8658dce3f3a098311385f5ce120669a30f895b5ce3f660c730b398dff42e660ab304d985eac139608eb1e1d5c5ce1b060d15063a585ce158625db06615f9ce8b461f70af39c77e4a6d96e738b99827ac70917673b9d982f143ef25473058e8ed843f660c731bfe85ccc15661edd05018202c121616e91d45879a2a8e71fe31db087ecc10e60c730b398dff42e6608b30559826cc2f5609eb0bf98242c11d61f9d06618260c157a1f130b748340c3d5173b3a8d98e12413d615eb0ef585ccc11660ab30b0585f2c1456086b0f74827a4e36673330fce5c6ce3dba7ab2a8d9d06cc76c161b38f7c8345a83671fb30639859cc2e660ab304d985eac121608eb1ef15eace2bba0d34ad59c582c4236090aa559df2cc158625310fb58577475617cb38b6e87b746ba20954a659d92cc197a0abd1608592ce19863f9b0fb587954156609bd12c85c2ce158620f105b587dac2e660ab30bd58242c3f3a09bd0f7459ccea8061e1ca399c2b0c19864193068187d4c6ba5733384de82af418e96333b899934cc2e2e0c570f2b9b8ca9a6745d32c999e14c2d860cef0bef990cab267083704db85edc806571338ff18365c116e166f066f9614cf4656e33847887f8cc86617f10b2b9c8ccf4670ac306619064c1a063a5ab919c2dac3ed617330559830ac2f56090b0fce87ba4157a7ce2b219c7ffc8ba6403324198277cafa54833abe98255c109e0b1f27a9500ce3ffe17e7046b858dc156e5693242955f4eb0a60ac306618340ca7a61fe30fff879bccba553d38ff19f74c3e2e65d2bee9c7f8ceba64f5304879974aeba71fe30bd79974e83263a5aa2e9c300419e21fe305c8829442ca21e51061b87edcb0a60ac306619064c1a0631310fce87b5c2f56086b0b9982acc2c161f4b0579877ac3dd209e90f89821a416520c190beb8234c1bae0af90622830942cf20d491e6885dec2eae161b066d82dc29ea71fe32b499214cf0a61ec304e18370c17860b133a299b14c3dd209e90b948200411e20b03056182dac2ed61f6b0b99822cc15660b33047985c2c3e5609730b4585dcc13960aab1ca8826043bd20c210510829343caa7ca31e68821c43f9a1ed10b048341416316c53848582acc6411745385948581413d24d75059c5e14e5412585385b59484c7f2148538400823c417e20bb7058092e4c2f561fab172185ccc1166160b05b58302c3dd241930f3452e4e9fc61f9d20c982dac3ed61733055985c2c13d6090b0ef4827a416520bd704eb82be4a3260b052fd25464e4882095330515064e3fc60ac306618340c157a0983125a55a4e100208f106a483724124a0aa51ea08576c17b6161b058d8599cbe2617910fc882edc16ae087106b985dcc3ee61733055985acc2f561f6b068594bb43f395f138ff18fc8cca2659130589857dc135e6b1310198a822d6270d1d0fe685f34187e0a5f06af9428ca3c6176326709d44e10fa551386518802aca2717ab0b9982dac541159138fce9484c15860cc306819844e11e21fe30fce8260c157a1ee90b058242c2e660ab304f58232c3e2617f90ffc83092a427080105b587dac2e660ab305998242c3dd209e90b348d10a88271e030f948cc42b02708010bd5831ac2e6609b30b0585b2c3d66450caff1c79546cae3bc2a7f1cff043f3a0cc305348db9a8fc75d6306045ef8e17c65be3b9f185f8ad7c70be33ef185f8ae7c70d1d04098798c1ac64eccbef1c347410261f2305919d78e3eba166305495978e2c3a09ed0f768302415263a7305918b642a3c70d1d05138259c17c617e306b18b1029dc7))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1733045982acc17e6160b0605832cc10d62d4327555d7eebdf6384904f5877ac2fd617330559826cc3f660cb30f7983644b9f60990af7dd06cc1b220991237d8b50c88265912a37dc21ac18d60ab304d982bcc3d665cfaa97dce124c1f562fb840087ba43f826150ae7dc200411e208e10bb08d84aa9f70991327dc23c452820a1139bd8b50c598670fb9bd8885043fe160fb8400823c483660d9104c8824442c22737b16a19e2041302214106208a38c3fe1737b8400823c410d60c6b0559826cc15e61eb30ff8885041301657b86c88264411c2176118895a5eec0f60800a4bdc313c3e3e2d42a8bdc347410261f2305918d952bcf71f073d165b9ee19e221e33d1682c6c17b60bc70f0e87bb413da47e2a53dc33d4d05a735b21dd82c6c3e0e45baae3dd8eec12e16c7b8568821c298f708130bf182f8c16463808a23dc33c410261eed04f682a4c18120b2318c5581ee3f4a0865063282994120217010b4e9df6aaf7717e5044659eee15265bbb14df87d72b77708130f19828cc152573bb858d82e6cfbb563bb95d982dca87770d1b1cd882c6c17b608e72a0188782ab7716f9109b596ee13f26da2a2ddc30041a3a1ed50b6a827942bca439d0fae586eee736599b0bbc832942c4a0b2504a7995ace076755b368d823cc19e60d7d0b6785ccc11661fb30b0585f2c16d60a2b06c8826441ac208110f8f830041a3a1fe30f21857e4e2761f133c148254c2f061f6d046187874180609c706e382f1c2c36091b058d85eec3d4e0d3b04dd87c1c17320d290674821a42db20a43042e829f43f521f410b6a5c4ee180208130b498240cd73608c30f1a857bc3d060dad300e82474163609c7068d87c1c3f0e164705138586ccf3a17bb0bb38279c2db20a93069096dcc2f021df50ba082f941919703bb2b59b46c11e617330fd982dac1b220ce136b55df6e9bb665db11f8823cc19e61733045985f2c14567b9b04a7820e4f4b57ddb8600821841b021fa0a6edd156c8bb60cc932edc2f54e73545db8fbb99b6c3e3d59db8b99822cc156609b3040585fcc3ed60b0b2f6ddfd6c15856edbb956833d41a360b1b39ad59b6ed5b6082504649696c47e16adbb9cd98b6c19ea2723395658b6e3dde16550b6587b2c13960bcb1fcd85ccc11660ab304d98202c13d617f30fb582c2c7092575b05615fd6e65a27f9b068198f2c3cd21ee8abadc7f8c65a217830f898340cc7961e6918495cd6e17b60bc7047399ccc43c17d5bbef19cf8c2bde0bcd0ef75d56ecb560d111979830aa8ab70bd539cd8332447e21f770479833cc2e6608b30be5828acf736094f20719cab43e3e552b3d2dd96ac2d9d5a5b847987bcc2e6609b305b585facdad5425b8ff1830ac14561733045982dac2bd66172b22dc33c43ffe1f6d0b76858742d1230f0b82dc7d442f5a1ff4b02dc33f4726234e2bfcdc7f8c19fa34e30b658862c7f35579b840982f1c11ce2132bdcdc2c0c15c20d34b5cdc240c175a1e34b9cddfa6c139a7d9b21cdc22b43e3d7d9b8f778295413961f1f0559824b4155a0c7311558be0ab3370b0305708364445620d34a8cdc24441322203522795fa6e92360bc50fa287de419f21f1f0457830bc3eee709b0f77833f469c64da30b6587b2c13960bcb0b99822cc156609b304798202c2fe60c730585906acc795709b8ff18204ce9863301058d82f6c11ce591b0bd185d8c12c61def054985a4cda361f130bc1823b415a67829060d85acc2c556d1b8478827ac2fd6173304d987ecc3de65daaac8dcb79c522e6da2a48ddd7ac3eee1f1f32b5823cc19e61ef30b99822cc13661fb306a587d2c2f960d2b05b585d2c145617eb04c8836444006384906708253c3fc6091132d59b5ac2d9e0d7d041c90fac3e26782904a985e0c19a608ed0fb68230c184a1def3b31858d42e0a0b1b04b39478c2fc615ef04119fd8a87d71fe306098240c3c6a0b931d795d7ae10261fff0fd8995ac11e60cf30f7985ccc116609b30fd985b2c2f960cab05b5828ac115617eb04c88364469c638490570833843dde094f0f8f996ac2d9e08392a959cab4dad60d7d2bb585a4c12061e35046182eb42f6a1e2d0af79daf42f46178d0ef7979a43cc60a92abb5c7f8c3e26782904a9823b43eda1def3b31979a4c2920b1b04b396f8c4dcd6d6b8ff182b0cdf462270aab5d758c4a21656b8478976ac11e21fe30fd9821cc14e61733045985acc185609eb0fe58332c7092626b0ff883384126a1e090fd6830943e260cd33c14589ae11e21fe30488913cc10ea09030bc4878d417260c24a235c23c43fa60bc50fe282094709209eb0af5877ac2fd61733045982acc13661fb306b982fcc2c160b6b0605832cc10d61ef32d1597aac146e5dab84c8836449b570ce1108c5d6ae1b9255ab939191fb2cb570d110421831d2f3571ef90457566ae100208f104c8836443ec20ce11b09506ae11e22941167157aaeed5608b7295553aaec25609e8bb55daaac2fce1ee918dc9d4ac13d15aabb95587ba2d55774ab041b94aaae557522b04f454aae3dd25cab04f48c6e4c2555cab85348210c65021f9cba55c7ba413d2642b2f95902ac91561df916a9522aeb406522b0efb87be416ed40abb79582e44ea555f2b86e493caade57772b2795d680cea55772b86569ecacb65609b73a955ecae2f6e752aad95c200411e2752b0bc887e4410a20c51046b858dc3c020b012e7e5d4ae7e86612aaa95c286c1a36089b0b0d82c6c1936166704738789cec55612b840083644d77241a3062082c743d51762bb0e68b79c2fc67de339f19ea2ab45709370f77928ae3dd26c2b04f4548ae10021e7104b8830842c820980b615c2004a85629d304c0550aed0960800b215c2c0c3e5231e30fa1560ae16061f2918ed520aec5460800b815c7ffc2c1e0baf23a5879baff9708013ee587e9410ca0baf04aa85b2c2e6609eb1c2485f643fc620f112ed8fe6ac7971f790f349dd2afb970801366585f243f92160f27655572e2c16090b058585ccc156609b30479831cc3ed60bcb11f8836446236) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8390f749625c10d20b1b05ed878ec10f617fb047387cbc19e2081306228be2c87ce240b0b6c82a141ba60949060454d5edaae0c73055985dcc9aad5d5792098793adaaf598b04005355e3ce209712ff39be5acaaf1f6b047582acc136617730b399e95ae2af08f134f385ccc11e609eb1c249995c11d62c7104d995812ccaf688706615195e2dde4a56bd2bc79c4df2e0970b52bdc0ac10dd4a57b4f385ccc166608f304f58e1248bcd5c57b2739515c862d4c5785138259ca0395457847887f8c2ff20805060287f5c2f5e0d6f0fb785ddc3fb20cc933cb85bbadf2f080106c88264410823a70b3cbd465cd28e086ebdcbc778c4a0e0823059e87e742bba08e504f4831bc3c160ca30459820bc14960b38b2cbc5b2c1b960bcb0b9985acc13660b3321e35465e19f20b752c4b82c6c17b60bc7047388784fc2e744706d6829bcc52e17ab103185ccc16622af2b14bd925c159e08390f278aa64580615dd2c29960aac92f45670421972ace78d589785138259c4dce61cd0bf18208c3e5e450705b18258c105e517b063782b44b0cd471786008347416c617630fae878f411aa0b210fca50c5e8a2e16370f5b82edc16ae1fd9067c9071aca2f08f530c55145ec82e09c506e282f1419f215f704fb823dcb42e1df6bf0bc5fec178e21e10f0e833c41026556b128882f4c4ce55a17ba0b8ba8c3ef20b7706bb825d4a60e31b904bb879dc188a7182ba0bd489c19ed541786b28d48ac82f6fe70afb87f64199268178fba9a79c2e660b33047999b9cb3565fe793e196aaadfcf1fe335f3877f417fa09f70fec9a29c16ea1f42b5f3c7f6412ea28133043947ccb70d43e7862282de4174a39e10bbd5379e11e21ff105ba88502cbcf0b753f035179e3fc659ab2cf3df5cc6ff969e78400823c43f660d7306c88264412e21e710b04821042f821e89155059b9e1ae617733d73c5ccc156608f30639966aae5cf08a30b919d78ac5cf0b6b047585ccc1366167332bd5339e16ea0d11112882642c9cf08d7048782e3c109e16770fec8332419f21f7528f99821c502659aab7b3c5ccc16d64546bbb3c240c120a3cf6b3b3d6d9c16ee0af906bb56d9e2df209f90fe752d9e3df21f2eb9b3c21ac418553678f5885d8c6a6e2f7b13db5759e88265852b6b3c346c1636556b12888251472e5456785b587dac2e660ab3059995e1ae2cf1fe305818240c2c0615e90f8987e7414d239b2bb33c5be4135d566785569c19c8ccf0cf90afb5e99e19e20ba51d398302413da0948a933c34742ec650a30ef182f8c3f7a49910b66858e4194615f4a233c2c842f0178678f7c826bab0cf5c7b0b9c5a19e2ec6402728515c19e155a0b2d0496857dc1abe74c7052f5be9e19e20bdb0bfd87d1c181273a70522822c4481609631a9b5ce9e3e0a550d05d293d945c1e308f052283514f44e5a63066d9eb342c360866acd3c5b6c3ee20d5104d78cc04dd460b2f050285ce2bd4f1fe33713877f417fa08570f5b85c74193a17d92d939029c178a2af105b587dac2e660ab305998202c121609cb06ba894c4928e4bf304005a29e16d61f6b0b9982acc16667546a053c20041aea1f4305b587dac2e660ab305998242c1396450cad93d549c198a0bc506ba87d0c16d61f6b0b9982acc5046090b04e58d95aaa4f2af105b587dac2e660ab304858272c1aea09552f1387d143eca2822af13cd95c72a16e278fff9eb1c2f2e0ab70f3785f64944d7a27867885dc4d34a7946a513d771c178a522786ba9089ac44f5bbb05d25089e5fb61e55068a8daec176a6e473c055509e18020921069082de2f04f1df905b85609e2fb25dc6b413ceeac2f014827a55987e741b060d1517885009e3bc609692a8957f1e1a3a51e30f3196dcc177a2506b3e3c34743dda1e63046682f8c3f7a2506b9e3c7ba460463230b1e3c2f44151143c78fb982c2cb5555dc7ad638e12413d61deb0b9982acc2d960cb30435835d43caa5df3106d5471e6f4223911b705071e100208f10bc887e4410a20c5104db85edc8d8f0b012a2e5eb1ec08e4f46ad63c35d48be56ac7840085eac18d6173304d98582c3d662150ae63c21dc155a0b56a663c3214832174c784009c51ca18e0981059887c54189a1f2b2ba3822aaa18f0cd1067283034bec6343106955bd1e3d0a0a88a7a3c5dd48e9577478622879e2ae8f17330459835cc19e64b86ada3d4d1cac8e089f242385e7aa68f097528f99f43416d61f6b0b9982accea8f08f30bb98242cd70d454784ba9f432f28f0c4906045651eeec60c08b4a3c5dd4ff95494786ba8b59ae28f0b33065985ccc15660d73057992e1adc8f1e550f5a834546d7556478400823c4104a384904f5877ac2fd617330559826cc1ae60cb30f79825c4b08e1e70ba23c33c41026092d12855111e2f023b0106cd5611e19a21f5118e85211e1aea091517ed87952c08f0d7528795011e2c0a0b29045c57e1e16d61f6b0b9982accaf0f17ab04858830a8f0f08f30b3996e1e47e259aab5c3cf344b5554b879e6895732e70f0cf1040982f6c178e3d410f56826b414394d878b9982acc2f5609eb0fb59f3cc19855987840985dc473e20cdb0b6d87bb42c360b1b05498576ca6854e878b7c87cbaed0f0b330f5985ccc1366160b05b5831ac50c609e8b943c8fc48345528791f897beac50f22511c30993ec5da55c87847982bcc3de617330559826cc16d6086b0bf58d9aad10f17ab04f5899aae10f608711f89f81ac10f08f3057987bcc2e660ab304d98582c16d6086b0bf596c1af60f1dfd105156c1e70920cc305618e78c51c5530791288264411e2294105089cdec5a863861387d5541e1222161115505141e1a3a0a2704b389b9cc39a0b631d6185f8ac20f4ffb06199f81e100275fb1409953ec1b2209913dfd824442c22737b16a19d01c1b06266b0fce8b98c3ed6098105598242c79e1740784008330c73b61f6b04c082acc18822ab0a403c23c43fc60cc30561820642c320a191ef9830929ff775fb1409953ecf7f652faa3fdc77e4ab557bfb84f5857ac3bd6) (ReplayFast.packedGroup 6 0x7b371d68972aadbdf45ef0567537be2f5620630b998584445e545efa4f78b00cb0561f292c29527be3c9e08392a959cab4d34a78ef059985ccc2c161ee90434830041a3a1f2f06229be9cdd465367245782c6c2d0a200b068387c1c98ae288118aa836043c7a6264bc77db55c18e60ab304859aee4915e082eb077d7e943c9e686f06e291b3c159e083934b785ccc166617ab1ec587dac1566090b35dc820bccece1f2f0f8283114174a1dfb0bfd8586c16360a1b39568cc02d2df080105f98582c18960b6b0f74827a47b160cc3056187eac1b06160304598302c3cd20a010f5487cbc2df2586f3956953ccd34a6fa7058d85b6c98ae1f710411835442e71586faa9585bbad0df5faf0b9987ecc16d609911ec58584440c55faf859985eacdaae3d311ec555ebe935e6a2f29eb9eebe100209910b0882444e6f679af0b9982dac1986266b06c185fac3f3a09b321f987bcccd5d79af840082ccc11e666aea4d7c2004186608251c249e20413d617eb0b99826cc3f661ef3358759abe9bce0980a357d47ccb95e08251c24827ac2fd6173304d987eccf95f1ef32cd5572be3fc6443711f89d2be11e61ef3353185ccc13660b6b0bf58d72a915f1f05375187cbaa15f0843052c582be16060d18a057c200411e217910fc88214418a20bf10f0082c04126e2fdb22359151c16d61f6b0b9982acc3e5617ab04858bd2c9a9e6e030fce9988c3ef2087705eb9d30c13ad712f8554879a42dd1612f8bec9d73cfb9e6c2f0bbc83714178a422f34a3910dc2dde55ab04375a8be3f6616730b99826cc11d66656a117c21dcab566947049b5b0be11e2542f05f89071aa85f5fcf0419830cc104a702f0b7791fecd4ad702f8ff18a04cc50e1f133afd9efeabf9f63cf33e7956ace10e50cf043759f3e2dde434f314390f3c199e17cf3956820e4dacd63cf8efc97b3a879f45f305cf5f73e3fc61dfd05fe85c4c9e9d75cfa76785de43bf216f90f578200411e25ecf0bc887e4410a20c5105f891b1abd9f16ef27859cd3a9d9f60cf06b79a95cbce616eea367d159c15860cc30b018ff042f566ac70b9987d843f66160b0b4887e643dd174cf84009083c1302090b058582acc13660c7305e58d34aa19f581324135833e3fc6554f35a7877f417fa4f4f8f5b9dd3e3e860b6b047585ccc13660b3323c35ad3e9a9e7d4f39a7d11ac886e634fb04388fc2869f608729435f53e1b8a0bc5221b5b53e60965fa4a6a7c2004c49e08f0aaa7c200411e2714f252782f14c49e5226a4a7c2924acd1714f8ff1877f417fa1eb70fa182dac3ed608eb0b9982acc136608f304e5859cc52760954a527c200411e258273127c5e443f220851062899cdad89f16373956824dae89f08b10522859e2c89f1de104b682a141511584f8ff187b0c13860dc305e182c4c176e084f058f87c74153a0a130fec95c3c2ef20dc505e282dd410260c3f0fbc826bc165e528f04cf9141ce9864137058d8233c17b608e70f7387c14b2360963054985c8ccd1e0b6b047585ccc13660b330b399b55acd1f0cc305618210c18060bcf18c5820e4dd45528f84009572c826e488f238782acc3fe609cb04aa879543eca09810f54828842dd1488f8599832cc2e660ab30fd982bcc1b22670f04c853c3e10860b850b2c55c3eecce630eb387d36ac11e1470f8400831cc15e66b0f84c8858441302237d26f358c3ee1ee0b2f2b7b82dd410021fff29078209447e208c9047985ccc3f660bf30b0585f2c1a561eab05b5827a415860cc3058187aa42c8209410620830342d22086d04da8a99aa41f640f393b9083e100209e90f749b0ac18e60ab304e597f8ac81f099f393b8200413d21ee9069494fdc13021fc1061082884132209af0fd985ccc3e560c4d06af830fc3d6217633a618a45c2ee153f784008590412820c410b9483644119e08730f82822cc16560c0d052f830fc19460831043c825ec1af6161b048d8286c15b672ad0fb855bde10020b330f99832cc2e6608b3055987ecc17e6160b060582bcc13d21ee911f8830fcb56e0d9104c8831043f821ea915b1879a2e1ef08010478824e4e8a608cf2abb82ccc19661733055987ecc2c160c4b057987ba447e20c3f2d5b8364413221fc13abb85ce42c126de0babbc7814dbc155778478830fcb56e7c770f628209484ee4a770b058782c12161733045982acc14960c73059c85ce41b22099104548582462254a77b13b98542e4ef160b3d738242ac4ef56b70400509de8f6e0800be3bd5edc2d8a23f10464823cc2e661fb30f398582c18960d2b05b5827a4c5f617390561822a42d2216d10b1a828d42fe957b784009fadc8f6f099f2ad5833d4daae1fb3063985ccc15661f2b0485985443dd2362104d78308414420bcf0626820e4188a552b06af9cab43d6217631a9b5fadeb0264eb72ae5955429d6f08012ae595ade3dd262fb05108c14413215ab78f3a823d4ab56099eb95bddcdc2ef27cb7215bde19c187d7cb78bec825d43fc670b70efe82ff43d6e09f70fa18332416d629d132ab5c2dec16e4b670b77582de474e5f36a05bd29ec19ea4f36af9bd821c47e26106a79bda0b4c3997737ae2b879d4966d67378f0082c0483057b3785678bff41a221658a59bc5f64100208f13c9b85e443f220bf10f5b82edc16ae5a0335019cdcc2ee579378ff19f8dcd46e0b130afb8332419f26816a09bd8b9c54117e378ff1877f417fa09f70fa18332416d617330599833e4caad6a37b61b85ebc11ee0cc9221b82f1470923ed134f35b0deefae0dc5067c85ddcdbae63d6a21bc7f8ca3e66fd70b9987ecc16d659ab056187bccd4c6090317685bf5e11e609eb22f35df5ef7ae090f0b3b83324e2ad7bd7b4eb85ddcdbae63d7041294f5eb90e23f0b1ebc7f8cda366d571c249679adbaf0b33065987acc73b617330559826cc16d6203ab4ebc33248cae61d7352b9295ac3af08f10ff19c55c2ff21ff904028301495ae0acf17fe8344413223c030b2c52b5ea6ae0b330b9987ecc1ae6160b06c8826443ce20ae10408878c43c9e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e8531e376906116230f106467a90674ce0b70d520c2f6c178e08e73a237c9061a3a08130f2187e1c1a8e172704b382f8c2fba1efd0b2e87ef42d9a1ecd0afa87bb41646090d13b87510619e21de30b338259c2c360b1b0aed85d9c178e0c093a23824742cda0c5ec420c33c412ce0b6711d582c6c19360bc704ed8d32b00830c0106788286c2bb6443ccfc0cc6441525ef818400823c5dd0217910fc88214417e21eb705db87804160216f1049baee0611eaab8105aba7005e701ab81b711b2e061ae6211b0bb97ce063f6233a704098790cda862fdb043bb6604167a0d83068a8330c2caa0b6b0b99827aca326169305eb82f5416ca0b3723519c8f415ea09631c42766063fc61f9d2bdf85eac10d609e90b9982acc17e60c4b05b5877ac158651930f498364c1a06348b0f547ba0611e25dff4b80835bc3ede1ef1043785ddd38024e87047a85bbd1802d4810b9987ecc2c1616cb065582dac3dd209e9624082b0c19860abd0fd5822cc18169c813e3f9f28b39030801048a85954128209810fe0828d42d21d4818bd5b120412160ab311c57120610266bb90f74827a44186082f0f97821a41a520acf06228cc0416360bdb04739560c2ee20cdb056d8586c1236177b06bd82de42ec60963236882a4c10624cc6cb80c7f8dcc021ec305e182a74133e15f74e00835d4ecce0c3f0f21bb805bc020ab305058242c3dd209e9488085e65ca0256d1235182f5415ea09af04c38361c2c360b1b0aed85b6cab75e5018678b44043c4a1725041c8233ce8a60b2f04d7879a4a6ce0bc10404828246bf9d101b4d2af8032203080105e78e54445420d11062085a437c03701f04d77780615e623f123877b80611e20b33065985ccc15661fb3057988fc4bb55e6018ff19dffda8021dfd0bfe85c74193a2af12bdf82dac2ed61f6b047585ccc11660ab304d9823cc10161fcb0b39827a41aeacc00ce00c34ccfe3e5f1f2c6c730069cfe7286c600c2cccd5da7686da00d7e1ce13dd40186ba8bf6cdbae4fff22a382dac3ed6173305598202c2f56090b0f74827a4f0fe1e690fce82c542eca1654d000c7f8cbace4413239998ccabfff16f706e682bda9fff5f8719685dffe2d3e63feabffc33c417b60abb043d85fec3e8e0bc706d394394181163ff85ba9a8bcc69e7baeaeffdcefc11e21fe320ff85fe43ff259ff04375e7fe188a6866acffc23d419920c250fa58232ca63e0ccaa0ffc25d4c6fe169f14099b3fced0e627f357f8242c15661f6b22a35abfe13d21ee90f6e82b0c16d6173304798f344d8556cff858e93dfc198670e31ced82dac2ed61f6b22b39759c2e6608b305598202c2f5617f3048593aaa9eff0abd0f748582c121617330559823cc2f561f6b1e688b6ccc225637f8ff19e9fc3bfa0bfd0bfe85c74193a2af12bdf82dac2ed61f6b04f487ba42e6608b305598202c18561fcb3b3f939feb13e0800bb3fc20043cd20a210fe0831d2f4ff5ab304f487ba4f0fe7687263f989fe3f3a6f670bd55f1fe10020a210421879a298ff08010f6e8577415523bc3302d5e1fe10020abd04de859a473b63f9b0b2a8250413017fbf85998e76c5cc61733055e8ddc2af7f160b048585ccc156617ab0fb58abc43f3973bf8ff182c4c3e3a0a9d04cf87f342f9a0c3f052f8357c1a6608f506649c2fc2f327867209b8233c10720801365f91c3c15661ff305058242c13d21ee920d1821a43cd21fb30539828042e6616b305a58332c8e7d6cbf859987ccc2e6608b30fd98582c181627910f74858443cd170bf85e788a84468160bf858d8259cce7e09aeaf9fc347419461f051b70820f4ccc5673f86229ac4a8e7f1ea9049c826bc188a17631a059aa7aa67f1fe3042a9ab7c3d8609c306e182f0c16260bb70f8e82a74187e0d33205b825d42fb208f12e0f82b0c19860b0304218233c179e083929ef83324847e0b33065985ccc15661fb30579976aa847f1fff36ab99b9ce4ee1fb30439831cc3dd209e90b99822cc1566080b0bf982aacafbe082d0f348200414020c21363d87aa2afbf08010f3482804152a0c210f54821c42ea27330a9efc57dc3bf269a53aef832ac2e660b332aef5d77e3ffe435eaaefc7ffc11e6781f0439831cc11660ab3052582aacb34e1e2d0b1682c6c17ea098d3d455db7e16d608eb0b99826cc11e616733f345ab7e3fc668df0efe82ff42e261eb704ba82d0c16d608eb0b99826cc166608f30b3985f64f03d68df847887f8c3ffe455f0bfc830143fae16ef0699902dc12ea17d92d4f97e942eee1e4f0efc91b3c159e08392aaf90d7e3c5a162d05fa82634f5160b1b21cf5557e19563b8b05555157e3fb2739f29cf902dc92bf765f0664825d450267baf0400823c42f221f912d8f5d97e100208f1040987ffcb73e1e75235785e4410a20b010b7882d5c8a8e61390efc82dac2ed61e2d0b169b50c2e6608b305fa8263413d61feb21cf9464c163616933bb382f6c11ce0a9304eb9646c12c60bd6adcfd79cc12ea0b572f9b5ce7e1a66539f843b98e7e3eea46aea1cfc30041a3a0d1b0b6d8581c1a0e1f0705139315c4dce1f710bb898734bd3e1781055082b543c7a1614af4fc30041a3a0d8104e082b543cfa1f94a34fdaee43f9d7a9fba5787f8ab53f0cc934375aa7e19e20bdb0bfd82f1c11ce0ba51d398281418120c250b44827b4108a09532bcd5e27e1a2250aeac4fce54418820941069a5c27e15863f810b018240c89317f1f8b529398abe3f16a5108085d9c11ce0ce70b0d82c6c1936574aad8fc21c41ae6177304ba8846aa63f1733055985acc1666090b0539928aa9a3f491f0699825d4187e08770fef85f642dde46aea48fdcadc3f62584f04ba9d87cf43e08d7048782e3c8c3d761f8b1b85ebc2c3e461f8fec91abaf43f1fe330979607c3bfa0bfd0b8987adc3fb21f432e0fc2dac11d6173304d982ccc11e616733c0fc8fc4daad581f8bec9a51c815e501eb80fc3114a6cd501f847887f8caf5e17f90ffc82014180a086f067a983bc178a08250b77877e49bde6def0bcc8210ce78e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x168cde88d4cfc9a3ddd1184128f62b3a2308010510859a42caa15dd0fce7d4471bc20cf9067e85e65fdc20b6b0fb5823ac2e660ab304d98202c1216167320d172446102615db0eed87f6c2c36091b064d8271c2bce0ce7050e97f1de8c20a92cf08d965cd3ce09550b998e0c4166674cedb08c2f8c2fc67be33ef18970b4c230d9104c8833843ec25506dd08c5eac10d60c6b0b9982acc13661fb3057987accb355d211866287b14178a384916b1877ac2fd60ab304d9832ccf95dec11867c9f81b58230d8b05c5a30462e6608b30fd987cccdaad9411867882f54147e0d330ef18599c3cce096705b38586c12360b1b064d8576c2e8e17fb05e38276c2ee2361740208202447edbfe18478823cc2e160d8b0ff8857a49e1d8fe18bd5821ac2e660ab305458222c3bd260aee3f0c33c415921ec906046ef86af5edbe1f8608b50b37c308017f7082dac2ed61f6b047585ccc11660ab304d9823cc101617f30485859cc47e25ea3126b7b7863f7a16ccd6f0c2094e05dcde1c46095ebb1bc31fe30f4e877f417fa3d0306e779786bcd2614938b19ef8b0bc30bf56cf0ae78619fad740ecf0ec78417f208370f0785dbc19de0cfd2bd76c7870582fce12f8fb8787f5c2ece10efcafb848d45fee1bd8387f8b7dc30bd561908790c2ee21f7105e887f44daa28040db70c336c13b6161b064d8209c2ece0b6735f17eb86100217c90fe48583c131e178f0ff1833f42dd2160b048585ccc156609eb0fb58e124c2e5fce1f1d08263589c2fba17670c7f7c187e16ef496063386180216db05b8824843d62d6c10fa08f80389c308130699877e5e2c20c6d6db0827b43ddaff61058d82f6c147608e70f73aa90488f60a93045ab5903fec30c0106788204c2db6164704b39478de8c20a9306738326c3fb60c0905e882dc4129a09211dd5b5b03b6c308130b0e8271c1b8e0bc70b0d8246c163615db0b1d85d9c148e0ca70b738259ca3c6eb4128e3a358415261e6374306358618020cf1068e82c8c437636e10ef1b9d0463160a250fee83534181209493345878843fa2d6c0f8b0c300419e20d1d0409a118590420b1b068d8591c12ce51e34930b498415260a6d0591858746dc209c706e387f742c36091b33458576c2c7616e705e887f44592e65910604b5b04144a7342e930c790dce41926186788204c3c8609ed7a3082a4c2ece0ce70b0d8326c130e1fdb057a9651be8c30d1d053682c8c6dc21de30fee879341119846184098224c3cc61eed4190ba18618020cf1068e8351c12ce51e333e38941c3bc60bbd0fde82c34121a1ecd0b0e832c4124209c706e3b5b042c36091b05a08576c74160c3b0604828941511fba1840087ffc2f921fc904c785e3c19fa16e934a38342c145a16b30b5578e8610021fe34cd085f243f92160f04c785e3c189e0d330efc82f5582420cfd0b74a06842c16090b04a985ccc156609eb0fb58b72b3343a9a10efcb6303534389a168d085bbb1343fea15750830fda3430d3305ea833c410261e43735060687c142f4a0ff50c7f8c3bfa0bfd0f5b833f4ee9daea1c750834cdb1818ea186788204c3c860bd54960b9a878242e0a17a508224d95420b1b595082f44181295210aed72a8619e20bdb05e3ad90365430c01046d85b6c3f0e164704b382dc43bea09217410b8b05ad8231550b22823051041f4a18600b8704af360d71049082c6dad8208db0fc38591c1182e6c17410877d4cd16517b05b1832351042166d11b87828618020cf104098790dc6420d71049083125ad8208c1539095e6c16361647334582a4dce4395210bb369c863c869521068e85e1c104e176704f3877d590420b1b0b238259ced86e2c13ef18a6b3c643fd213c13b0c862db68321858db2083fa430c010f2187f441062d6c10690878850a420d4504a4858ed2a43161b04c38271c15ea1e1cc290c204caf360b1b0b3d823ec14ce09670b1c9d13d42420b230f8682a4c54c2161cd090d33844b95c1218600833c410261e435910857b43c920a49641082c6c2db6167b047d8299c12ce0b710fe8820c5ad8216390690859e46b560b230f8682a4d70421766d910c33c41a3a08130f21b008417a61ed3641082c6c11b616db04b38941c17c61de3043e8328c4016e82105b882f443e1a0c090aedae0862c36098704e389383d0430c01049085ec390431e433045620861a3a08db04b39db0c4a0e17b13a8982f8b80430c010409b3705178278270490b5b041182e6c1059182a4c2ece1f6704738339c2c36091b058d8326c188e1f5b0fc387f6c2f621df5426062f0610260cdb056d85b6c2c36091b058d85e1c2ece0a47300e877d415261fed059182a339b830cf1068e82f443fa2083106048576c17b61fdb0b0d82c6c19360d5b06038311c2cce1f870673931ec3bea6d630fee83053c3830cf10409b3b04181215db0fed8586c193609c70673884cb9d83166d05e8858747e960b70eb60c3004888e17a0f360c300419e2081305a082304ed860b1b05ed828ec11ce601d2bcd8302415261fed37a364b0610eeecc0f160c34743e467ed90b4660b062bfa09b706c782dbc2fbeb8c0f660d1abc6406ccc18bd5821ac18d6b4c18b9982acc13661fb3057987accb70d84c18678835c5b481b8c1867e91abbb18328d10b77821dc187e1fdf2bd7623066406f0c18bd5821ac2e660ab30fd982bcc47e2bf4104c87fd069916161cdfa0c8df42c22737acfa0c59554e8216cb0f658272c17960c332ced75d0610ae1657287979d06af7636e0d3a0c20043f4a086505d78307cff361eeecda0c21bcaf5deb418600833c53a8293410b0e827b562820c08c9a0c33c41b8e0bc7048d82c6c187616db7720ba9033a830c01067885d041ae20bd10604827b42c3a09c706e38586c12360a1b0f2385b9c2f020b210f10833355c82216105868b6436283ee41041d830ec1476161b048d82c6c14360adb0b23b390416e1ee4185e89913b5c830a857b20739062d62094d34137d9062d0a2160db20cc3c42c39d64186788204c11260a6d2bcd827b41812) (ReplayFast.packedGroup 6 0x9b30bf58e1232ee30cf10b338259c2c360b1b0aed832ec2f761ea7264595e6b56e317ab043585ccc15660b6b0ef58e1248a8de3718fecb378346e309eb0ef585ccc15660b6b04358c80c7b15ed718b96a17835ae3082511f88a0d44885f5718fd88a5ec59068530cab8c2c6d5481e571847c9fa2b4ae31f4f046787e730ae308010fff82f242f921fc9040b8285c3eae0cd70f078343c151e1e8f04c78363c2f1e1f8f0627834cc19fa8e70cf38c33c410261e850b29bfd031ce317d9633882f14709209eb0b998582c9055c671e2589bb2de762172567d8829dc155a907106e287de4141e0c0f06baa17843e1e08130f2185ba412160b0b0559826cc18e61f6b05e58264419860ac30f418300d5d620dcd0447bfac416360d87047387b9c3bceaa4145d896dcc15260af50f368f7f320e3482b0b058242c11ea17330559823cc18e608cb0fb588fc5b761cfb1867c920ac2c16090b0b9982acc11e60c73046587dac79a208f56dd8c36441322480705fb820e5176332d10ffb7cec611ea16e90b058242c161617330559826cc11e609eb06398232c3ed60bcb11f88364413220cc30561820459d620a770556a17843e1e0a0f575883734111e1eb17f5882c6c17b61e3b0bfd82f1c11ce7a67062288d043fedfeb18b3d823ec3f0e0d4704b3a11435d630bb50f2a73ac619f2480705fbbcac57562694704e685f343f9a088f515887c3b756308f1050287c14e6ea0c250b04836243fe1f2b18ff183614184a0d933c7187c4b45631e4305d2877ec17f61ffb04038586c12361f1b064d8576c2ece16e705c387f1ce88e740b057a712c61a3a0d49049287c94154a1ea506e48f50414ee15db0eed82f6c2fb61fdb047a8586c12360b1b0f8d8326c3d7616670f9d87eec144e16bb06739a51c139a17cd0fe6ad844111e1f0f067c87ba412160ab306398232c3ed6d1d106c88330c1586081106b09201c3d060c0305fb82664173217e9041e9e7fc2db21f5d06b48f12b6a630cf10409829b42cda2570d298c3724195a161cc298c200411e217910fc89945b32630ae10581a70c352631f8314808230c3e7a0cdd0fce744c6100208f10fff82b442ea208d13745820b43fe20981067682c443f11ce3185ed85fec11cec7e13113758c63fc60cab26c382aab4c633a0730e6718c654aa61ccc318c2a958121fa31cbc88b50c10d60ab30ef58e1251461ca3185e68808b14630b7576087c8c612ea65dad918c2dd5ae81d23184ba9a5eb246316c511f8823cc2de617330b5982a2c1916398ace18c3444108676df0461730c611e21fe30bfc83014baadd4318b4482c4595421f6d3186710c63f3a6e4b11b1821ab706308010478a1f442d020b910bc887e443be20bf1041b87adc176e09370bec833f4968a0b1b0b3d823ec3f0e0d4704b3adf431fa385e105ab7df4708a20bd6dbe8e5f4568a20b56cbe8c33e557026e233739835cb0fa36b4548e87ef4664062f910fd976f462fb2ebd0cde8c33f410ddebd1867e87bbc2d3edbe0c5e8c2cf56ba1f3d1867c9fefd06a22fdb3d3f87ba413d238493c3fad7437ba3b9e10b4b777461a3a1e632db982f8c3bc60bbd0beeb27436ba309eb0af5877ac2e6608b305598582c1816086b04f487ba47e869d110f34727461a3a1e430fae8c22c3df9d1d18fec89e4323a30d1b05cd85b6c2cf608fb0fc38591c1a8e0a2704b385f65cda20d7d05f185d8c8d99d6d1856897d8b2da30cfd04cf79b47ae820c01067883475d9a20a510b2882544186e1e3706db87edc1a6e78270bab833e5b9a2173728f1b8b043eba0d6376f0773463f9a564722f97b3461002ea513eedacd4564a21fe36e289347d51a20b1304cf857dc3f9a0cc9052f9c2fcf3fe09aed468e6d0561a20cf90bbb95ebb61a308f10ff1bbe05a6a21ec50412820142eee1fcd0637a7d47baa20c010bb19428ca4ce79ff0ef182cf41b620acf04118328c2f02082f0fc08984cd58e17330fce9ee5c14d60ca937056cd462edede50e9a8f71449a3eef810419830cd5bc183518b0585ccc13d6e950eea8e6544195e1f2f05bb9fefc3f9a7a7f05578e124a3c65f3f04f5877ac2e660ab30b05821ac8d3d99518f97aa543d2a338492d596a546195e164f50008e12413d61deb0b9982acc2c160b6b0435827a4c8561ee8ef28c26742d3e09f77f709347c19f21fcd0fb58217c15661eaf06009499c1b6279ff0bc08373c3f023950f528e29442ede84510f57629461002ec515928c7e9410ca0baf048f824042e02089d0b4ea7d043ddddc5185fc833bcaf5dec51c628833bd08a209aec628ed14417f257aeda28e114417ae1f2f2bd7791461a3a0d630fde8233308a31eb129337e14790a2a85142f091b44bca257aed428c24dd3681c8518b4fa1785ef21f0518ff1aa2441a66e79167c8afe442e26169f047abfa837f2308f15bc882fc4126e0d75475073e46bca2b7917bc8d13442d3db791c3c8821bd2f230b752bd779e475482c4e175c8a8e430f2308f542f0a4e45c722aa4175c8c7ac41636167b047d87e1c1a8e0967293364e474722e391a36895ebb47230c01068e8204c3c86aa41110582c6c16b616db0b3d82dec3f0e0d47051385c9c3f4e09670f1c857d4cf8e92917d489d38ded2209c706e38586c12361767061d85b9cf7c60a9306b6996443dfa36e106b187ef5e4824d4906b882d041511f6918678824743c3a0d6d0b8482dc519c21f4d376c7ea4619e20813624883024f7c60a930aed8586c138e091d0b29af24325230c0104f6832c4f04e0ccd0ba09119b79230c01068e8204c123a1e1d04298db843bc6083d0fa682ee4f04e17410b187124619e2176706738586c193609c70fed8adc351231fdf043b82e7c2dde08f52bd77424610020cc9336693b8c12e1c091af3d82c6ce70dff119ea0afc462bb60bdb0fed8586c16360c9b0b338289c19ce7be2eb88c32ac1556e7118b9982acc16660c7336ab7ec46180209c91ea0830742bb62cb110588586c1946174106ad828c326230c2b4608828ab46231f5d0bc087c8c2e82)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b0efd54c21541aea9e295894ae784100208f17e5485e443f220b37415482d5d59525e517d6460aa63f9af570fe54e62a43f62aca9067ebe1449a3daca98678ae0c57e92e5e12f349661c1afa1eb106589a694181252cd0512a6fc45b2598a9fd64bc4a419fa098d5c189f85c16361f8706a38259c2beaf3d1057bacca4dbaedb2904008bf6cc27245473e5182dac3ed60d15058ab10c42e660ab304c08202c1216712eed94c2f14709209eb0b9982ddc2d968bd128516cca658c2bec905e287d14158ad631384f91bcc16ee7ca305b585dac2ec650a30b99822cc17c60b3d722885c2c1b1617ab0b75827ac3fd60a630fb68210d886271673da592da3e25325c32fff6c4a610ae1eb75b14833f49a3ef7915c189f85d7c530b1b7f5887abb3c530bf57a64a6725145208570f5bad8a613ee0cfd268f85f3412beb83111059f85c1636167b047d87e1c1a8e096759a8628a77ba2ebc905ab833f5cf9216f70400823c43fc66dd717ed824542caaffc9058da3dc556e217650fb287e7413020d830b34a3024178a1f45056287de484b6a37106619d28da8621f130bb587fc4120608b30fd682bac3fd63a60ffe4c200556e217650fb287e7413020b3d0b348941d181217a305e2ba7c3cf93b8313f0b82c6c2cf608fb0fc38351c12cef6c8f5e4c200411e2edc90bc887e4410a21e01058085bc419fa0cf9268faee04104a384928b6821c3db930cfd268fb672570627e17058d859ec11f61f8706a38259ca3c6d6c9067cb7543b393c1c9268f66727e392b1c9042bb5d05f7a23b60f8e4ee0c50991b1c9867e9347d839209f705abb3783839317cd04af87cddc6e1bec9da008e12413d61deb0b9982acc2c167366fb64d478c16eed6c9868e85d8ca146526704d8b0b25a881fac9867e9347b759308f10ff185fe43ff20805060282c5c3fae090f0bd7835bd1a92ecc9043770b2610fa0b2306518802c46e216453bb17b32611eadf497c64ad325e9931fb176b86d3262eee0cc9067cb0d242f9aa3494264dceecfc2df8c98400831bd81921777066487f349a3e32030bd5831ac2e6609b30fd987acc4905c0c9dfa491b4537a24d1edfa4ee0c5cf21df49cde89347d4e920c6f236887f35706217772f349661c3d621f2ed3a4f8d243f620cc90be6833e414dea3493f0baad2644160b1b0b3d823ec3f0e0d4704b3a7d43c693e1e10bbb68d2770620a6ee1a4d347c640617ab063585ccc13661fb306b987accf4ad8d49842aa0e24816e097570a485ddd55e20acf3d9b834441b160b8b0b99822cc3f66160b0f9987eac13222d4306e28830bc2930cc95608937bdae227b3751c48b50c19f24d1f0f74821a5c7120a6f05e6831bc3e5e0c454fc4a692416364c57137382c8dbf119a49840982f6c1576087b0bfd82f1c1b4e08e705d2a79c41526096305f18599c3cce161b048d829ec2ef6178705239dd1c3bea1639065c8328c3e0a168d05469505c3c9db84984138309c144e161b048d82c6c3bf609c70b3387eec134e0bdb055d82e942fc60be34f38b7e263e463154cfc4d87342dfa082706138289c2c4e161b048d82c6c3e361dfb04e38599c3f761f7b04d382f6c15761e7b05d2a79c462aa1de33ba38328c2c71e3898fffaaa234713160b73888242b0713dd8978c47f6263f6a16110b4a776265a8617ab0fd5831ac2e6608b304d987ecc15161f4b05c587acdd31217770664833e4184a0d4336ab7a626ddb672ad6618954acf66df189a68fada24e55a75ab050d8346c11362de70faa8586c16360c9b0b338239c3c4e17e320e687cbb6d131fff0bbb83325da121e75067a87d542eaaac116b889ecdd7912aa8984c6820b417ea1f2f5944c5d8c188a26e7058d85fec178e08e711e395ffb79130cf1053782f3418de1f2f0622abc2531120b6304b1945ec2fc64c574bb882c6c10121ec70bf695e6b31130c01068e82f8c5bce16670f338586c12360a7b0bbd85e1c104e0a470b1c879e4a84e1df504b4a8c435e130c0104098328c8a0e17e3058d8599c3cce0d6705ed82aec10f617fb05e38369c11ce161b048d87c6c174a177b0bc38291c2f369e710efa82a4c2d1a09630ba09509c1741ed09bf0b8878c16360a2704b39315c4dce61cd4c84829bc179a0c6f7c84c7c8c164631550f97664261a3a7be306b185d9c3eba161b0f1e8271c11aa0b4d0f0e684265a869790e084c332514618109844e9a5ebfc130d0577b86f826189e9608ef04c7a441186091104da85e0c3fe20b350fd687c4bac130ae13057658263fb21f1f06ab821dc3fbe0c3f0b77befc3b4131fe30b8587c2c11160c8b0b99822cc156616b305b582e2c10d60beb0461aa4c444e1bc09867985bcc116616b305c58322c7fc18c09c1a887ba3e81308f30b9987ecd4c21940999e887ecbc813e00904ce8367410ae1eb705c78587c17be171d064e87f7d1013aaf10b4f835d42fb20cfd4df0780261a3a08134ff88357416ba17c30fe1a7dc33fe3d7f105e48305c11ae0b0f0fecadfc616eabbf0ebf8e6fc42f4a0c970b1b8343d0fe31fd97df8c7dd577e3639f66608b50b37e383f12a798313c12ea1f1f0bec8b50c2f56086b06358355c10eeb4c0c1f8c33c555e29af17378a07c43eeaf9f12f34ae0c4b30e52cd0658828941812386f0aed87d34706df9f1d8f885a5c126e1fd978f87a7c61b060dbd06618a8c412d5f1f1dd78a5e4363e317d95ee8bb5c419fa4d1f2f28b378303e308010fd282194112e0a37048085c04113a169d127187bbc3fb2dbd14fa079bc619e2080934d2995e43ceabaf1dee88d08db7a19af1840087a057ee1aaf186789d6ac8746a8f1497882024880992f18678a23c4ed7a94f10fb885dc549e21f31060482f6c3fb60b1b064d8289c98aed4f186739f78b29e30cdb5318adb8349e30c010fe885e041436552b0b0d8336caaea1770d478d8524c39ae5e0c478d5ffc16360d1b0b6d8289c873e1f710bb8987357e222c96dfb8e15c42e1ddf71a38a99b0b3ee30c934a087bdc63dc23812d7b8c35ccdce6cb80c7b8c7bccf53e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc039fbec85abb007363ff16a1821ac15660af311f89979b5fb30d1b1b94ad6631fb30a276b2c7df66e55aa999068d83494114a09a5058db38c30fb30d1d04098209c2ece67bacdecedfc43e3a0a9d50ec879d5e812ac115308b336574221fb3043985ccc11660b330bd9857cc2e1609f30b45a5164179e1de9732ca95c410720c3f0699b8764154a3d4105ed87f6c16360c9b05139315c4dce0ce7736c9cf8d9eb1e1d9a15bb136343b30c3f069987dd5b5b20d5f74d48297d85b20b1b215b9315c4dce0b230f918c554135de6d985528f50498ae26e70fed8c5c4fbc5dad9d56c9ce1d8c62dcd8d56cd0adc43c68ad9d52082c6c144e0967262b89b9cc39a9908e16cdce1cc03982d98afc9315d7d5226e6ee6cc2a95fe219cd9a62bb53c44dcdacd98efc9d6ab99b30b6b047585ccc13660b330479859ccb355a4d98fefbefc389b31fe35f04b8264173a179d0f618270c1b860bc306898595c176e1f1d054e8784d9932099f7fcc8332416ea0bd5067cb0965eeb20bcee7acc297dd3520d5efbacd707de812d711530887ecc10e60c73053985ccc11660ab30b5982ccc2f6615f30b8582d2c2d160a4b0bb98332c3bd2e6590467b7564847e4d1eeeacc35f512b217450662a856411e21fff05fa826bc108ade5905788262479c21f05336682cbc105a0b390468823a445318959d0acaf964140a1f050597b9ea5cae1a159852faa6a41abeb28904d76f966135ede598622ae124174a1dfb0bfd8586c163617676b2cd315c839a26e6f32cc200416060ae11601bf8241632172912a087b142e8a311304c0904dc118609310474858841b6a1f88e12cec6a43f6608730b3985ccc116609b3059985c2c1b1609f30b45823ad28b30d110421be1641606dd990fa17e1661002bfe10af4833842cb2789f0ba28331418d20cc304618260411d20b5122d8830d41211ff998afb96adceb560cf52e0fb3a657d320d110421a98443f6608730b99822cc2e160d8b0b458292c135ef3990fa18330c16060cc51ff07ce67bb3208cf0af4b7ba42cb2789f059785d143e8a08e9059c7766616060ae14c98833143d8a7603047485c636b330d1d04098286c11362de70b0d8326c16c609630b338789dfd321f5cd4ccc204ce55a64fd050d8346c5bce161b058d8258c2cce08e77f4cca6fc1525be9985e7aabc43eaaa6114a04b6a639d330825046288fc50d320bcf6cd4aabc4119e552b395661a661a2208434c98af023b5330bcf0ef4aabc4e55a0a1b068d8226caa562de70b0d82c6c193608cf0b338239c3c4e2c03059485f8d7d520b2ee64cc215411ead8990afbb5267e9920cfd268f95b457062bf492f349a784b30dd8998664a5b449a3e17cd385f8357d706260bf3f0b74267e992b8312b687826610028319460c85e943f4a0865063282994112e0a37058782ebc183e09010b80822742d3a17d9438c71c6616ea8108c38cc2f543eea739b34bd8332447e21f770479833cc2e6608b30b65828ad863234e30f7770c6755e27a5ac18cc2004179217c90fe4820a4102e1f570b078343c131e9af10fecb18643fee9e190fbaac46414eee4093956954ac47860bf711f8b58247fe208f2d88cc23c419920cf906748582c121617330559823cc18e65daacf0cc33d4816e7e1710f19a0b4163661cd06839315c4dce47170507718663eea8619847887f8c1a2208433c4f8362c1716178b0b99822cc13661fb305b5833cc2bd61e2b11f88e1243d2208c306708240c2faa4cf30ff8630662fb2f419dd64a9064192e16370b0fbefc34833e819060b8235c171eb7f0dc0cc790c164e166719d77a067f5520975680c72066100208f10bc887e44dc45d0198400823c59352efe905308598410aed7416ff4c5a446e261fb2f7f4c200411e2a2e90bc887e4410a21eb76df4b9fa619f26e2306b985ccc2f562d4357b876fa616ae75ab067aa5ba5f3d216d772049b13c3eaa0a1b068d8226c5bce552b0b0d82c6c19360ad70b338239c3c4e31b9058185f8c104a16c50411afaa413ae76e33a297e7a61a2208436a748e124502609910b488231415c2e1e906618a04416d5e1e996a1b68243f5615e9045982e2c2cb1dee9ba618cc043e0aa8f1058db38c43d8e0a450b22b7dc32dd308130fbc82f5c13ae45073a6182c6d51e20bdb0bfd87b1c11ce591b04b182a4c190a0ba50522b7dc345d3b4e9067c87de577e2e8e90b8e832741b9e1eaf0697827dce9868808da74fa3a55ed1d4e984f5877ac2e660ab305b5821ac5a861f432e5582c0c6741e8e98ff1aefc417fa1ffd0b8e83444b83e24430662859646c620b8b0b99822cc3f661f3306799e07b5ed31fe35df8877f417fa17fd0ffe85c74193a161304898373d5ae2f56904fba2024eb566edb395687d5414360d1b044d8b79caa56161b058d8326c3e9e166704738789c580617e35f5482ca41a5df5698fd88347410268da94ed482fd5d75287a9058d82f6c1576087b0bfd82a1c178e0aa706d38239cfc2e09d50f1fa9844b83ef4096b8887ecc10e6fee1122185ccc11660d7d066287b14166615f30fc5824ac2dd60a4b057587bd43c461eaf1f858218c188ab84905d2a79c41526096305f1822fc2cce17ff0b0d82ffc2f0e1df5049fa9ea42c7e0cbf055f85afc3d7e09bf06df82efc2f7e1fbf043f831fc14fe167f0f3f825fc16fe1f7f067fbfea413fe15ff0eff85cfc3e7e0c4316207fea63c861eff0b7f82bfc167e08ff0b4185dfc3e0a0d7f0697834fdcf53d1310b9c69ea62eaaaf094c4461ea698ae26e7059187c8c62aa1eaef5d4c263567520b1b051398734a3c5b3a985ed82f1d4c2293110fd985ccc15960dab322dbf62414e99da9842fba6a412beb2890f57636a6816e0cf534169f85c43c661cd058d8341c98ae26e7238b87abbb3530b030570a48c3d3530bcd40d46a6a6179ad090e4d4c5a5c126e169f4f546c6a61b22099114a087d8419c20a111550606a6e28e66e768486faa61a3a72e7040967aa61002a85116a185eac10d60c6b0b9982acc13661fb3057987acc47e2) (ReplayFast.packedGroup 6 0x8775df06c5177c8a0c610bf38285c3e2ec145854ba051614ae095743f86f917ac8a0bf90b8b820dc3c1e1faf0bb7833bc3fb2bbf0eb22e34141a660cf5692285de43bf21ef90bec820043e5efb0573fc87c04190208570b2bb0c13a48b08f10ff1be21413b21ea50f1285c95688a17f90ffc830142c1e0baf06b787dbd57f1b4458400823c43fc6e8450be487f24105208170fab8263c2f1e98f8f422c2005a08a0c81042b8595d73f2d740e822e8114146e091f58bc68117ff0a1e9d0f5ba59e3ff0b1fe3694287b0c17860bb72e0fa6a15260aa8f17c82b241416360c5b055d836ec18f61ec705e38239c3dcef6850597a7a14119e083905e78210c135eafd95ec28a45c6a6ea6050fb86f61610260b6304b182a4d330a0d7d30e68278c3e86082754fc8300c2c361e5318c58356c19b639cb0fb86661619e2081370c2bc41410a6082752988586c929e17ecf0c2c300553f217e305b39f80419360cc1220567a1616060ae10b0282ca52d720b38fb42d646d750a61cd5f5485f8c2cce0b670b0d8326df9f1ba858413b6ae43c4d9a85867c87de42bee09af0597aa3c5f20adfb8e942c200411e2fbf10bc8a1fe551e2f905648282c6c18f6cc850fbca9213990bf9e90b6b820e415aef6f90411be6e5490b09d72c8da7ee417adf8858becb42143eded9797442c2f6c3fb60b1b064d8339d1fb21f2ee842f13641a920dc91ea082f6c3fb60b1b064d8289c4dce4c570673b9b6410468fd9416c9fa853a0afb05558287a7410aec7f8fd82c20042f921fc9040b87d5d6ff1ab058400823c5260a17910fc882eddd7f19305e1828595d460b81050afb70c16100208f17df8829842cc2d7f8ce82c20043f4a0a65429c87ddb1a0b1fff0b6f8277c2f2e0ab70f47879bc3fde1fd95df07e41617b61fdb058d8326c144e9cd921cf724162db67e7321cf7c416839a0be305b38326c13b61f71530285dc3020b0cc963bc7f8161b4a7386df02c2e7c51a25ea6cf02c25d492f64a2ad702c2dd5a421ce058bbb877e41b92f4c95c1891b4537a26946d302c3004506e0cf0c302c5f9d5ff24d1edd02c2e742cae095705db87edc133ebc050bbca5b45c40a0dc923337881770624d1f06afbbfe42f9a15f6de02e5b441026c00506a487c94154a0dc9060e8f5042bee15db0eed82f6c3fb6161b048d82c6c1936166705738579c6dc20ce74f08996442f9a70bf0549b77441abdc005a68fbbfe42bee17cd06af9e19d7061eff98efcb42635ff30b5747e8877e570625e50dbfce88e414edd7f98ff38a04c540de7f9a15b822bd8ff31eaf43fcc200411e2fbf10bc887e45d7f3e7e905ab6afe7dbf21e4f041c82b3cf66e0d1106c582e2c2e6608b30fd982dac3f562d436e8882643dbf30b031c7182a2c2d161733045985eac3c16176b16a1960ac13d20dc516016e7e65a8617ab0b9987ecc76c1a9f98400a33e42d020b910f5b82edc7a82d9797b7c82b5c107216d7042183445f3d20dc505e287d15c3d24ce6fb7cc790c3fd20b030570898d41872fc790bccb73e595f24d1f24af82b0c158a6d4ee57cc35f45a8617e347f08599c16ce0b290b0d8326c13aefcf9850d8276ccb75dcf9866287b14178a082516b18364319f30801047887f8d1ef217c90fe4820a419ae098f0bc78f505063298f9c30c87fdc10720bf7058182b85ac124e4b054585a2c131617330459826cc11e609eb043985dac105623f16f0463de63fc699790664a1de4173a0d130fdbb1de619f29bd8c3bcc2005c6f21fa504328319414ca1e37060f824042e02089d0b4e8f504e735e3798ff1be8c43bfa1ffd06db85c75b2f29d79ae0fa984448861fb30439833143d8a1733045985a2c71c61f4f041c8373c1a223630ecbccf505c1319979c23ca91e41b92c279704ca59e562f308010fd28219418ca0a65060f824042e02089d0b4e9ce6c104a08c511f8a1a642d9ed9a9041c8253b2cf31fe37df8ba3a43ffa0dcf2e0f820e448861f4f0f6282b8470260a8b0b4585ccc11660b330479821ccf03dc2798f1b836ddf7e1fc798600833c43eaa17e30b3382d9c2c360c9b050d8276ce55a0a510b289e09b48f309f70fbbbefc308f31fe305ce87b0c17860d130fdb857dc7a825c1f626c85c9540f21f553c619cab340f3a9b973dc87de4165e09af6fdcd646d3f73afd905b18258ccb760cdb04ed8586c19360b6743ec79ee618020d1d5e88835f42fc616670f338359c16ce161b048d87c6c19360a1b069d8221c13b665bb0fb885dc4165e0d517cdc8233c107217e905e78210c11860c0306cc87b042f021fa90550824f415a9f9b9857082c0c2c0a0b294b5c9011b53731ec505e2b2ae4179e0839046782b841606e6b90bf18599c16ce161b064d8286c13b665bb0fb882cbc1aa217390594a5ae657e2164af35cc35f4c39a745304138789c165edab98b0d8326c19b6089b32dd72ae618021e430bcc83444108617e9061c87fa5f17217e306be987342dfa1f4304138789c1806161b064d8366419b6093b044d996ec3ee21ec10fd47e2e619e2166705b38586c19360a1b04ed996ec3ee217710597835442e7209af0625822c42e660c090504aff833e73cf39779cc285d5e730a977df873ce610261fff659c87f4c1a661e33051987a3c12de1fef05498239c16360d1b3956b04243dedcb39e41cb08e43f62b239719c87ebd6fe1e339ec9c820041992b7f10fd2829958e329d399ea09ce1c3fb60b1b064d8289c4dce4c5706739f78d7d520823429cdf56c2bded6d10617764e610021e750baa87d541992b7f10fd28219418ca0a65048085c050212656b1ea0b736411e60bdb0fedbec443bde1733058d8326c2bde0bcd06b985f2c1a560a2713739315c19ce6b9b382d825c57d52519b056888803647308010be487f25c4730b75588c688e63ceab118e11cc2005707217c90fe4820a43c1e0a77566c837243cea83190674a18642c161ff70b99820e411e623f111e16e0e7f7e21faf044e87ddc1b92d230e41cc7ffc3d1e1fef401cb40e670921deb0559821ad4211))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5706dba4c53662b08df5e8a74c56171e87f0c98ac5dbc2c3e0bdf0b8e832753dca16dede8ac7ffc172e0cb70baf82b7d9a2ba51506cb822dc151e17ef0faf8337df7e1a5158400a04543d0208170fab8783c1a1e098f0bc7b5e942e1e9115053b833e580c991158656b8694189e0d337732604563fc6abe505ce87b0c13860dc306898595c176e0cef058fadf94133e0c3f0699ba8542bee0dc90556877e41aead498f50ae5b4419f278670bbab3f94139a1fcd0be68297c1abee41506a48f5042d92dcd94c0abf814e17e1ddb058d8246c2c8e09670af3a4193c82bb831626cb0b643c4a0b1b04b39ac4c135d9815840982494154a3d41040eb73642bb61ddb0fedae8142c36091b064d87c8c164609e35c0c8579c19ce9f80e7f2d599c9a3e0d494f086df9610aa0c3f0699822b5c34a09754df2857dc3bf2a99904d766f963f620cf949826af96100208f161f28320414c21661042bb559412eadfe8e1f2c7f8df9ca099d0efe87ff43d6e176f0b0f85c74193a9ee504fb8372513ca08550fef834cc155a1df906ba833f49a3ec8515c18af8a5548189e58b4f832b5c34a72ad068d82c6c11ce210104ba87f7c3bf29679517467b963f62c2e50b4f87f7c1a6608ad04ba833e41992bd2571728f5042bb60bdb0fed8586c16360c9b0b338289c19ce61cd736c9ef8d45ca085ef172e75e5e831a2e5f4d48257b85cb08f50664bd443f9cbdce5041bbfb13b9cbc4e5042aa939410021fa50432824042e02089d0b4e833f566c9a4e5867eb559389cb0801407285a042c6e09376ab2b439416ae0cad70d2821dc1a66e9a4e872c33e45a8617ab0b99835cd903180e5ffd2b7d943ddefbf0efb2fefc410021fa504328319414ca09010b80822742d3a55a321cdb86943e3e8b650fbb82dd596ca0aa5067cafe9396cb79ab3bed62d961b921df969186cd963dde08f50b2a85b2c3d9609cb05e585ccc11660ab304d98202c13d617f30fb582c2c70925edaeab2e81950aca0b9105f38335df7e18565840087ffd9cca17c90fe48205c3eae1e0f068782a3c3d1e0d8f0fc7b5e942e1efe6504568313bfccbe1a50627834cd418aee658efcaa664141dce65db328315c136efbf0db32c7ffd4cca1797055ba5e434ccbfa6506cb822ddf7e1fa658400823c5a0ca17910fc8877c4106e16370bdb821dc1a66826504e6822b5bb4a0936c132eb194126eec65566caab1416adec658f3ab569358cb0855047aa5195cfd20b5706e4a181328cbe7e905ab877e41b92ed71268f97945e0a2aa41442082c6c2cf608fb0fc38351defa1d065d918befc320cbddd15a98b244340cb0a1746d270196189e6ecb5fd27fe962f4afbf0dfd2c2154115ac9a4cfd2c7ffc2d6e096f0eef87bdc3bf216ad601c75e9610aa8570cbd2c27350f4a0d6f3d63821bb0f4b17d941d2824dc2d3e169761d2b8e9417ead3a5064f824b57c09d3a584c6833e4b68de3a5844f82cb57c09c3a59714af813074b7ac7042b823d4e29ddda58400823c42f221f917ab89731b1b4b0c610bf387c5d0289d5a5f0d2a96943f6287f8d2d2c2d5cd89e0d1b058d8239c4202087774d2c77e553320bd6e4d2e7ce5c34989a58fff87b7c2bbe175f775282a7bc34beea50b618795c2f6e1f8f04778347d3d4b0bdf43f87ba963ffecd455a5282fe4162e1f170feb830dc2c1e0baf0f37835bc3ede8ca50b77834cd59b2177725b3833e4dcf65e7b053782c6d85b20c6f05e69347c5a8617ab063585ccc13660d730f59b4243194b0da5431885bbb694b1fe30fffac294173a179d06898595c12ae0bb70fdb833bc13be17d9061f834cd59b2a304d852c7f8c3ffeed2504ce836743bfa0bfd0bfe8215c14ae0db70bb785b7c2fb21fdf0699ab36413ee863104baaf494bcf621e3373d82c6c12be0bc710f0b0b643c3a0dad042f87db4179a4d1f06be85b543daa1e1506b2b74937a4b1ef963fc774963c6a37010fda7b497b78a1fd3066287b14178a1fc504128e1245ac609eb0ef585fac2e660ab304d98582c1966086b0f79ac4942e2ec1c4d892c2005f78aac255e12bf8942f921fc906747f897f44ab62516a1ac8c59c4a087743f873897421217e714fdb13636c4b08010fd28219418ca0897051b825d4cad5fa25840082a941b92b2250fd282994152e1f1f4e9c87ddb644b82252f3d82c6dfc0a0c610bf3a8423044b0d57043ba7813784b0b9105f38335c3c6eae04d612c7a94194aefc5721282e4417ce1e375084790961002b0250fd28219418ca0a65044b82a5c146e09010b80822742d3af230d812cb50d404a0c610bf3a5e43404b80255a62b40e3004b08f10ef8821dc3eea47fb43fc7bf16100217c90fe48205c142e1f57066b8313c905647fb06a1ac46414edfbc58fff85e5da789dbc5c96285f65178a0c610bf3bbce3178b1fff4b62b8f15a78b0ab70f47bfd13c78b83c505c88335d84f183c585eab0715238acdc50627834ccdd96e098e6e2c2005e38a1fa504328319414ca0a37048085c04113a169d2ad1b13643eea1f1f0efc87ddc199261baf8e2fefc46b4e23a7626c647161b4a0aa506e4afb13838b08370f07bfb163f5efbf0df62c2004e70e0b1b2f3dadb142f921fc90faba83136d8b1f1f0fbaa1fe32d8b08010fff8220419020be70b8b85e5d158a0dc90ff3aab1619f21f75558262b17658a0d3306ab6cb1789b261b306ab64b1610021fff04ec87a94134a0ca5626287c0411020c81063082f9c2e2e17975a62c355ca6da1fe704ba833e58609c4c5ec6282e4419ae1e377df87631610021fff67a2b03142f921fc9050b8783c3d1e0c4f29b6a8317c4720a76e062c7ffd7e8aff458ff7befc37e8baf397df887ebc17aa1f7558bc73d16100208f10fff82a042d021791062885f9c106e0ab7043b94db4dcf65e7b10f182d5c3e6e0b1b067c88784c03abd1106d682cdc1afa2d4305e687b542f560d650b99834ac3fe9cd458f3aa151417220be7066b830ddca8b1e3706db87edd0fe18545d8a285f642dde0c3f06278355c3e3ef1450f5ba9363e28b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x177705569347ddd02ce0543c8689561b9259ff0bbb6095778aa97a5268f6f156139a4b675d646715610aa17d90b77822b41a66e1a5522a85ddc3bf2f7d90f976915619f2b8550552ba2147a81b8558664abe549a3e4b67704cbfe5443c68ad9053782f3418dec2d9058d89b9df2124c56ffcac79d55822edf93d9b820e43c9daf9596a185eac2e661fb3054587d2c184a0d4304c892d9dc132cc311031820e414220acef5caf7254139af395060bb5253e72bd395054ba3693a72b1fff76ca878dc2d6e0db70fdbb7654115a0c76eecac34dc19fa7ac6f6caf9c543ffed595040f8787c2e3ef714eacac7ffda52a85950b61bdc5413bd85958fffaba542dbe17970ff785f652e2ad565054f8b50c3bbe086b069687cb42d5a0ab30f2f87e7c3dee0af3067c8f3459461ae95ff8aa3c556e2af295754ab9a5413ee9714f34ae5c543fc61dfd0ffe82f7c2e3a0c9d0beca7b93d52b17d9668a8367c115a0a3ef94ac2ab4147ef714e94ac7ffc2bfa0a1f0bef87b7d2e2a1e9f0456820fbb92bbf15464a857f4143e17df43f863257692a168f738a6d257c92ad49585878213da629e495f2a287ffdc12a16df04ef8577c3f2e1fef040fb1c543ffe1fd96ab2833f5134a9fa5054f78257828aff157b8a85b0d3d49ff15868fbdc537e2b1fff063082f9c182e1797062ba3c563caef7158becb34536e2b0aef0beca94532e2b17d9527279c5611be17d95e8a71c562fb21fe30fffb4c55662a87f10afe877f43ffa) (ReplayFast.packedGroup 3 0xfffbe35417920a17066b8583c3d1e0d8f0fc7bdc53f1ab08f10fffb435417220bf10bf38235c156e09b70bdbbdc53a1ab08f10ff187ffdd72a0bf90bfc87fe4100a0c05058b87c5c186e090f05d785ebc2cde1e6f06b782dbc3ede08ef4e2a821bc2dde0d330beca6f455aaa1779067c87de42eee1f2f041783724155a4d1f047ab38150f22f4c91980a55c48da1ad55cd2a8209502aa0aa506e48f5042eee15db0eed82f6c11ea6a570b0d8246c163609cd0fe685f342cce1f7b04a38346c2cf61f870637a7d4414dd8155c12a8329411ea6a5704e6a39542eeece05632a639563f621fcd0be6831bc14dea34955a4b0b638cabf4c92368aa9041636feb10f976695744aa82550652823d4b3fe))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 4 ||| neg 8 ||| neg 20 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 60 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 4 ||| neg 8 ||| neg 20 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 60 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 4 ||| neg 8 ||| neg 20 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 60 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103)) (b4 : f 4 = false) (b8 : f 8 = true) (b20 : f 20 = true) (b27 : f 27 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b60 : f 60 = false) (b72 : f 72 = false) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [8, 17, 41, 54, 65, 77, 79, 90, 99, 113, 120, 144, 168, 193, 206] := by
    by_contra hno
    have : (pos 4 ||| neg 8 ||| neg 20 ||| pos 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 60 ||| pos 72 ||| pos 84 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 8 : Nat) ||| 2 ^ 17 ||| 2 ^ 41 ||| 2 ^ 54 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 144 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h8 : (2 ^ 8 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h54 : (2 ^ 54 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h8, h17, h41, h54, h65, h77, h79, h90, h99, h113, h120, h144, h168, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 54/2=27 by decide, show 54%2=0 by decide] at ek; simp [b27] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R1.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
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
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed33Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L1Data.link m sz extraU0 extraU1)
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b27 : CertH5.Sinz.extAssign p w 27 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, true, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b4 b8 b20 b27 b32 b38 b39 b45 b49 b56 b60 b72 b84 b96 b103


namespace Packed33Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xffe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 49 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 49) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 49)) (b49 : f 49 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [98] := by
    by_contra hno
    have : (pos 49).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 98).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 98/2=49 by decide, show 98%2=0 by decide] at ek; simp [b49] at ek

end Packed33Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L2Proof : Packed33Bank.R0.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  let p : Path := fun i => (s i, q i)
  have g : Good p := by
    refine ⟨?_, adj⟩
    intro i j h
    exact inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨w, d, h⟩ := projection p g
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
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    have hx' : x ∈ ([0,12,48,60,31] : List Nat) := by
      simpa [CertH5.ports, or_assoc, or_left_comm, or_comm] using hx
    exact (h.ports x).mp (Carries.port (has x hx') lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a
    exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports :=
    ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u0.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed33Bank.L2Data.last (CertH5.Sinz.extAssign p w) (Packed33Bank.L2Data.link m sz extraU0 extraU1)
  have b49 : CertH5.Sinz.extAssign p w 49 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (48, true, false) (by decide)).mp ⟨i, (coord (q i) 48 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b49


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 :=
  (Packed33Bank.R0.main (Packed33Bank.R1.main Packed33Bank.L0Proof Packed33Bank.L1Proof) Packed33Bank.L2Proof)

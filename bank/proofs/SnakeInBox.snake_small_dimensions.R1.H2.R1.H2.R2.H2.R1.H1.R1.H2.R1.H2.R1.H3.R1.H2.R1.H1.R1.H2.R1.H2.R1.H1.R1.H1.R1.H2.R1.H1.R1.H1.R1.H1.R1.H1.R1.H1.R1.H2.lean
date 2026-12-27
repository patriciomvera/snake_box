import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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


namespace Packed32Bank.R0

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
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(35,false,true),(35,true,false),(48,false,true),(31,true,true),(31,false,true),(25,false,true),(47,true,true),(25,true,false),(7,false,true),(11,true,true),(11,false,false),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(35,false,false),(35,true,false),(48,false,true),(31,true,true),(31,false,true),(25,false,true),(47,true,true),(25,true,false),(7,false,true),(11,true,true),(11,false,false),(7,true,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed32Bank.R0

namespace Packed32Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 4496351235) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 13087334531) (leaf 9866141827)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187))) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 108311090339971)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755)))) (.fork (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21442020302851))) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))))) (.fork (.fork (.fork (leaf 78624276406403) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541666164743)))))) (.fork (.fork (.fork (.fork (leaf 22541666164741) (.fork (leaf 79791760605864921497911300) (leaf 92918464454791))) (.fork (leaf 110510650499207) (.fork (leaf 110512261111943) (leaf 92918464454789)))) (.fork (.fork (leaf 110510650499205) (.fork (leaf 110512261111941) (leaf 110512261177481))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))) (.fork (.fork (leaf 24740957888517) (.fork (leaf 42333143932933) (leaf 42334217674757))) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 81000834017453136398098442) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112711552966797))) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 25840603750407))))) (.fork (.fork (.fork (leaf 43432789794823) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526))) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723245044590043146) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113811198828687)))))) (.fork (.fork (.fork (.fork (leaf 79724190736521) (.fork (leaf 88520417992845) (leaf 88520417992841))) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)))) (.fork (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 45631544647683))))) (.fork (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389)))) (.fork (.fork (leaf 46731190542357) (.fork (leaf 46730922074117) (leaf 46731190509573))) (.fork (leaf 83418980840616371454885892) (.fork (leaf 117108525670533) (leaf 117110136348821))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117110136283269) (.fork (leaf 122109329903209914249134212) (leaf 1237015))) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 84023517546408279781031942))))) (.fork (.fork (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159))) (.fork (leaf 122712686017380005652349062) (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390)))) (.fork (.fork (leaf 13745439023113) (.fork (leaf 48929945346069) (leaf 48932092846101))) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 26) (leaf 154))) (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 2080595979)))) (.fork (.fork (leaf 3959644179) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547))))) (.fork (.fork (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 12550660251))) (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 88521223397525)))) (.fork (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))) (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843))))) (.fork (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 88521357615255) (.fork (leaf 87421577519247) (leaf 105014032031895)))))) (.fork (.fork (.fork (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 53330676293663) (leaf 53330676293661)))) (.fork (.fork (leaf 53330676293657) (.fork (leaf 106113677910161) (leaf 106113677893777))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))))) (.fork (.fork (.fork (leaf 54428711542787) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 55528088969221))) (.fork (leaf 55528357404677) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (.fork (leaf 125906229436549) (leaf 126945623549545180858433668))) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 56628003266567) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))))) (.fork (.fork (.fork (.fork (leaf 127004935774343) (.fork (leaf 127550160291368085293949090) (leaf 127550160255335989672951942))) (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))) (.fork (.fork (leaf 57727112241161) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))))) (.fork (.fork (.fork (leaf 92919941079177) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 33538124898317) (leaf 59927477723149)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 130303739076749))) (.fork (leaf 130304812884109) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))))) (.fork (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 1433647))) (.fork (leaf 34637770743847) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 131403384938639) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))))) (.fork (.fork (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121)))) (.fork (.fork (leaf 35737416605737) (.fork (leaf 106114751783057) (leaf 132504104607919))) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 106114751733905))))) (.fork (.fork (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 92487031319405306755432466))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 134702322573477) (leaf 134702859460773)))) (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1499191) (.fork (leaf 65424767508519) (leaf 65424633159703))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 105015642841255))) (.fork (leaf 135802505322675) (.fork (leaf 135801968418983) (leaf 135801968418967))))) (.fork (.fork (.fork (leaf 135802505322663) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558569))) (.fork (leaf 35737953558553) (.fork (leaf 35737953443865) (leaf 66524816023593)))))) (.fork (.fork (.fork (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529))) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 136902151184565)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 1531963) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 1548349) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 35738356211759) (leaf 35738356211743)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999)))) (.fork (.fork (leaf 4362575929) (.fork (leaf 8657575997) (leaf 4362543153))) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601)))))) (.fork (.fork (.fork (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))) (.fork (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225))) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))))) (.fork (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 55531042086981) (leaf 46734412128261)))) (.fork (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115941660810297348) (leaf 117111747322053))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))))) (.fork (.fork (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 117111747289221))) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 56630687948871)))) (.fork (.fork (leaf 56630151012359) (.fork (leaf 56630687883271) (leaf 98531217821735768226848834))) (.fork (leaf 98531217785703672605851654) (.fork (leaf 98531217821732469624815622) (leaf 118211393167559)))))) (.fork (.fork (.fork (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679))) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127007486173319)))) (.fork (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 128107132035271))) (.fork (leaf 119310502125705) (.fork (leaf 128106595147913) (leaf 128107132035269))))) (.fork (.fork (.fork (leaf 128106595131529) (.fork (leaf 128107668906121) (leaf 137826103698209809360273604))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498))) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 59928820162629)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44535388872717) (leaf 59929625501773)) (.fork (leaf 51132727140365) (.fork (leaf 59928820162573) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932))) (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 130306960629963))))) (.fork (.fork (.fork (leaf 130306960629957) (.fork (leaf 130305886822541) (leaf 130306960629901))) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 1695823))) (.fork (leaf 44535523106831) (.fork (leaf 61028331806735) (leaf 52232104534087)))))) (.fork (.fork (.fork (.fork (leaf 61029271330891) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382))) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 131406606491851)))) (.fork (.fork (leaf 122609439694991) (.fork (leaf 131406606491847) (leaf 131405532684431))) (.fork (leaf 131406606491791) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))))) (.fork (.fork (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803828366) (leaf 1712209))) (.fork (leaf 53331750412365) (.fork (leaf 101553901283135817486237712) (leaf 114912858317001)))) (.fork (.fork (leaf 132505178595533) (.fork (leaf 132505178595529) (leaf 114912858284177))) (.fork (leaf 132505178595473) (.fork (leaf 132505178579145) (leaf 114912724066449))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178579089) (.fork (leaf 132505178546321) (leaf 102158438020455122562727954))) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)))) (.fork (.fork (leaf 1744981) (.fork (leaf 51132995625029) (leaf 64327672045651))) (.fork (leaf 51132995624981) (.fork (leaf 46734814781461) (leaf 64327135158293))))) (.fork (.fork (.fork (leaf 64327403610181) (.fork (leaf 48933972254741) (leaf 64327403610133))) (.fork (leaf 64327672045589) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510330785989) (leaf 121510599237781)))))) (.fork (.fork (.fork (.fork (leaf 134704738771141) (.fork (leaf 119311307415701) (leaf 141453323896930263275028676))) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896928613806145684) (.fork (leaf 141453323896930263274913940) (leaf 1761367))) (.fork (leaf 65426915254295) (.fork (leaf 65427317907539) (leaf 52232641470487))))) (.fork (.fork (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 135804653068499) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 142057860602720521998090390) (leaf 1777753)) (.fork (leaf 53332287348821) (.fork (leaf 53332287348761) (leaf 66526963769429)))) (.fork (.fork (leaf 53332287332377) (.fork (leaf 66526963769369) (leaf 119311441764553))) (.fork (leaf 136903762043093) (.fork (leaf 136903762043081) (leaf 136903762026697))))) (.fork (.fork (.fork (leaf 142662397308512430458568856) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 67626341195803) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837)))))) (.fork (.fork (.fork (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717709) (leaf 121510330736797)))) (.fork (.fork (leaf 139103053717661) (.fork (leaf 143870437670901272314216604) (leaf 143871470702081848601378972))) (.fork (leaf 143871470702081848601313436) (.fork (leaf 1826911) (leaf 53332690001999))))) (.fork (.fork (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903))) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 105785658223678075989245982)))) (.fork (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699579551))) (.fork (leaf 144476007398866557538582686) (.fork (leaf 1843297) (leaf 53332690051153))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70925010329693) (.fork (leaf 70925010329681) (leaf 70925010313297))) (.fork (leaf 106390194929471084095537232) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)))) (.fork (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (leaf 98) (.fork (leaf 6913040483) (leaf 7718346851))))) (.fork (.fork (.fork (leaf 6778806339) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))))) (.fork (.fork (.fork (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))))) (.fork (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 64328208785445) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))) (.fork (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628))) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567)))))) (.fork (.fork (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500754985)))) (.fork (.fork (leaf 66527500738601) (.fork (leaf 108807751488355205487820872) (leaf 108807456308923179341512744))) (.fork (leaf 108807751488355205487591464) (.fork (leaf 108807751488355205353373736) (leaf 136905372803303))))) (.fork (.fork (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136904835915977))) (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489)))) (.fork (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 128108474212521))) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904835670185) (.fork (leaf 1925227) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 59930162339885))) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630988) (leaf 110016824881924623630630956))))) (.fork (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (leaf 148706731317236538923385004) (.fork (leaf 148707174039094307952623788) (leaf 1957999))) (.fork (leaf 69826438291535) (.fork (leaf 61029808201775) (leaf 69826438094895)))))) (.fork (.fork (.fork (.fork (leaf 110621361578709332567834702) (.fork (leaf 110621361578709332567834670) (leaf 140203907735783))) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759)))) (.fork (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 149311710749391465442230446))) (.fork (leaf 141303419363565) (.fork (leaf 141303419363561) (leaf 141303419347177))))) (.fork (.fork (.fork (leaf 141303419314385) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720))) (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)))) (.fork (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 66528306045013))) (.fork (leaf 68727329300565) (.fork (leaf 112434676557187077582389300) (leaf 112434528969722038816768052))))) (.fork (.fork (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))) (.fork (.fork (leaf 136905641074869) (.fork (leaf 139104664330421) (leaf 134705544077493))) (.fork (leaf 151125025727869210456785108) (.fork (leaf 2023543) (leaf 69827109511271)))))) (.fork (.fork (.fork (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162455)))) (.fork (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519461942))) (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))))) (.fork (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415)))) (.fork (.fork (leaf 140204310192311) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790))) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393833))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)))) (.fork (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624))) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))))) (.fork (.fork (.fork (leaf 8523849851) (.fork (leaf 8255332459) (leaf 935920755438411884356153589818))) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599019)))) (.fork (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816755))) (.fork (leaf 17114816747) (.fork (leaf 17114816731) (leaf 17114816699)))))) (.fork (.fork (.fork (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099)))) (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293))))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224768245) (leaf 141304224768221))) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 141304358985975) (.fork (leaf 140204578889967) (leaf 140204578889951))) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383))))) (.fork (.fork (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785)))) (.fork (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304224751809))) (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 4210947)))))) (.fork (.fork (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4210951))))) (.fork (.fork (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4309257))) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4292879) (.fork (leaf 4227349) (leaf 4243733))) (.fork (leaf 4276501) (.fork (leaf 4210967) (leaf 4260119))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))))) (.fork (.fork (.fork (leaf 4292893) (.fork (leaf 4325661) (leaf 4342045))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369)))))) (.fork (.fork (.fork (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4309293))) (.fork (leaf 4358445) (.fork (leaf 4210991) (leaf 4260143))))) (.fork (.fork (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4276531))) (.fork (leaf 4325683) (.fork (leaf 4210999) (leaf 4260151)))) (.fork (.fork (leaf 4276535) (.fork (leaf 4227389) (leaf 4243773))) (.fork (leaf 4292925) (.fork (leaf 4211007) (leaf 4292927))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4358465) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4276549) (leaf 4211015))) (.fork (leaf 4260167) (.fork (leaf 4211019) (leaf 4292939))))) (.fork (.fork (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789))) (.fork (leaf 4292941) (.fork (leaf 4309325) (leaf 4342093)))) (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292943))) (.fork (leaf 4227409) (.fork (leaf 4260177) (leaf 4292945)))))) (.fork (.fork (.fork (.fork (leaf 4309329) (.fork (leaf 4211027) (leaf 4276563))) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4276565) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4276567) (.fork (leaf 4227421) (leaf 4243805))))) (.fork (.fork (.fork (leaf 4292957) (.fork (leaf 4211039) (leaf 4260191))) (.fork (leaf 4292959) (.fork (leaf 4227425) (leaf 4260193)))) (.fork (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227433)))) (.fork (.fork (leaf 4260201) (.fork (leaf 4276585) (leaf 4309353))) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055))))) (.fork (.fork (.fork (leaf 4260207) (.fork (leaf 4227445) (leaf 4243829))) (.fork (leaf 4276597) (.fork (leaf 4211063) (leaf 4260215)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067)))))) (.fork (.fork (.fork (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4358525))) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4440453) (.fork (leaf 4456839) (leaf 4424077)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440461) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4538769) (.fork (leaf 4424085) (leaf 4440469))) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4407711) (.fork (leaf 4424101) (leaf 4440485))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255)))))) (.fork (.fork (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4555181))))) (.fork (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4555183))) (.fork (leaf 4407731) (.fork (leaf 4440499) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4522421) (.fork (leaf 4407735) (leaf 4456887))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555191) (.fork (leaf 4407743) (leaf 4456895))) (.fork (leaf 4424129) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4424137))) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))))) (.fork (.fork (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4440523))) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (.fork (leaf 4538829) (leaf 4407759))) (.fork (leaf 4456911) (.fork (leaf 4489679) (leaf 4538831)))))) (.fork (.fork (.fork (.fork (leaf 4407763) (.fork (leaf 4522451) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4538839) (.fork (leaf 4424153) (leaf 4473305))) (.fork (leaf 4522457) (.fork (leaf 4424157) (leaf 4440541))))) (.fork (.fork (.fork (leaf 4407775) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4440549) (.fork (leaf 4506085) (leaf 4407783))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456943) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))) (.fork (.fork (leaf 4555249) (.fork (leaf 4424181) (leaf 4440565))) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959)))))) (.fork (.fork (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067))) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))))) (.fork (.fork (.fork (leaf 12214951990) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13690830859))) (.fork (leaf 13691347020) (.fork (leaf 14228217940) (leaf 14362435670))))))) (.fork (.fork (.fork (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667))))) (.fork (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))) (.fork (leaf 16644137080) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416))) (.fork (leaf 11543928876) (.fork (leaf 11678146606) (leaf 12215017526)))))) (.fork (.fork (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14227767315))) (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 14362501206))))) (.fork (.fork (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))) (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 11274616867)))) (.fork (.fork (leaf 11275624488) (.fork (leaf 11544059948) (leaf 11678277678))) (.fork (leaf 12215148598) (.fork (leaf 1531939) (leaf 1335355))))) (.fork (.fork (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14227767331)))) (.fork (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278))) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))))) (.fork (.fork (.fork (.fork (leaf 1794211) (.fork (leaf 876579) (leaf 1925155))) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))))) (.fork (.fork (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 11274772520))) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 112161460944936) (.fork (leaf 116559507521576) (leaf 117659019165736))) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275165736))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272))) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996)))) (.fork (.fork (leaf 100067101294636) (.fork (leaf 12550766636) (leaf 13087637548))) (.fork (leaf 14698250284) (.fork (leaf 15771992108) (leaf 131952938975276))))) (.fork (.fork (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 12550783022))) (.fork (leaf 13087653934) (.fork (leaf 14698266670) (leaf 15772008494)))) (.fork (.fork (leaf 131953073193006) (.fork (leaf 16308879406) (leaf 136351119769646))) (.fork (leaf 12550848566) (.fork (leaf 13087719478) (leaf 14698332214)))))) (.fork (.fork (.fork (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382))) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13691740236))) (.fork (leaf 14228611156) (.fork (leaf 14362828886) (leaf 1794107))))) (.fork (.fork (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376)))) (.fork (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13691805772))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14228676692) (leaf 14362894422)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912))))) (.fork (.fork (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (leaf 116561923440716) (.fork (leaf 14698512460) (leaf 13691084876))) (.fork (leaf 15772254284) (.fork (leaf 131955086458956) (leaf 13691150412)))))) (.fork (.fork (.fork (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 117661971955796))) (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 15772319828)))) (.fork (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740))) (.fork (leaf 136353669906516) (.fork (leaf 14698594390) (leaf 15772336214))))) (.fork (.fork (.fork (leaf 131955757547606) (.fork (leaf 14362239062) (leaf 16309207126))) (.fork (leaf 136353804124246) (.fork (leaf 876635) (leaf 1925211)))) (.fork (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955))) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403))) (.fork (leaf 16644792440) (.fork (leaf 16107044971) (leaf 16108052592)))) (.fork (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419))) (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144))))) (.fork (.fork (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048))) (.fork (leaf 37716295688) (.fork (leaf 37850546188) (leaf 37984780302)))) (.fork (.fork (leaf 38387613732) (.fork (leaf 38790381618) (leaf 38924746820))) (.fork (leaf 39058980934) (.fork (leaf 39193231434) (leaf 39461732434)))))) (.fork (.fork (.fork (.fork (leaf 39595999320) (.fork (leaf 40401535092) (leaf 4964915))) (.fork (leaf 5046837) (.fork (leaf 5046879) (leaf 5128809)))) (.fork (.fork (leaf 42149421623) (.fork (leaf 5210739) (leaf 5227125))) (.fork (leaf 5292669) (.fork (leaf 5309055) (leaf 5374599))))) (.fork (.fork (.fork (leaf 5390985) (.fork (leaf 44297167421) (leaf 5456529))) (.fork (leaf 5472915) (.fork (leaf 5489301) (leaf 5538459)))) (.fork (.fork (leaf 5554845) (.fork (leaf 5571231) (leaf 46176444995))) (.fork (leaf 5636775) (.fork (leaf 46310679107) (leaf 5653161)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 5718705) (leaf 46981849669)) (.fork (leaf 5735091) (.fork (leaf 47653020231) (leaf 47787254343)))) (.fork (.fork (leaf 5898951) (.fork (leaf 48592659017) (leaf 5980881))) (.fork (leaf 6013653) (.fork (leaf 49800766029) (leaf 6095583))))) (.fork (.fork (.fork (leaf 50606170703) (.fork (leaf 6103631) (leaf 6259443))) (.fork (leaf 6341373) (.fork (leaf 6423303) (leaf 6505233)))) (.fork (.fork (leaf 6587163) (.fork (leaf 6595163) (leaf 113))) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555)))))) (.fork (.fork (.fork (.fork (leaf 21441483431939) (.fork (leaf 83022322917507) (leaf 118482109776551452418818180))) (.fork (leaf 112711552835717) (.fork (leaf 113811198697607) (leaf 48929945346057)))) (.fork (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 100617059360903))) (.fork (leaf 127005875364007) (.fork (leaf 95119232770189) (leaf 130304812884139))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 25841409253391) (leaf 105015105904783))) (.fork (leaf 131404458746027) (.fork (leaf 106115557073053) (leaf 1564735)))) (.fork (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 137221566992414602499211398))) (.fork (leaf 131405532717199) (.fork (leaf 139639713815582235803861134) (leaf 139639713815581685712470158))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510330785941) (.fork (leaf 122610110882003) (leaf 135804653084887))) (.fork (leaf 135804250415303) (.fork (leaf 142661511833270045606740120) (leaf 140202699514015)))) (.fork (.fork (leaf 128108474425541) (.fork (leaf 135805324288227) (leaf 128108608643239))) (.fork (leaf 147498100627510491568734376) (.fork (leaf 132507192107217) (leaf 8255332443))))) (.fork (.fork (.fork (leaf 68727731888189) (.fork (leaf 4342037) (leaf 4358517))) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4456863)))) (.fork (.fork (leaf 4522399) (.fork (leaf 4456897) (leaf 4407751))) (.fork (leaf 4506063) (.fork (leaf 4424169) (leaf 13422362635)))))) (.fork (.fork (.fork (.fork (leaf 13422911560) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 109962437656616)))) (.fork (.fork (leaf 109962706092076) (.fork (leaf 109962840309806) (leaf 109963377180726))) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13422362691))))) (.fork (.fork (.fork (leaf 13423370312) (.fork (leaf 112163608428616) (leaf 116561655005256))) (.fork (leaf 117661166649416) (.fork (leaf 13422518344) (leaf 14698479688)))) (.fork (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496))) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 15] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 1 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 61 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 3 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩, ⟨(sz.holeEC 0 (by decide)), ⟨(sz.holeEC 1 (by decide)), (sz.holeEC 2 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 5 (by decide)), ⟨(sz.holeEC 8 (by decide)), (sz.holeEC 9 (by decide))⟩⟩, ⟨(sz.holeEC 10 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 13 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 14 (by decide)), ⟨(sz.holeEC 20 (by decide)), (sz.scInitC)⟩⟩, ⟨(sz.scStep1C 1 (by decide)), ⟨(sz.scPropC 1 0 (by decide)), (sz.scPropC 2 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 2 1 (by decide)), ⟨(sz.scPropC 3 0 (by decide)), (sz.scPropC 3 1 (by decide))⟩⟩, ⟨(sz.scPropC 4 0 (by decide)), ⟨(sz.scPropC 4 1 (by decide)), (sz.scPropC 5 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 5 1 (by decide)), ⟨(sz.scIncC 5 2 (by decide)), (sz.scPropC 6 0 (by decide))⟩⟩, ⟨(sz.scPropC 6 1 (by decide)), ⟨(sz.scPropC 6 2 (by decide)), (sz.scPropC 7 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 7 1 (by decide)), ⟨(sz.scPropC 7 2 (by decide)), (sz.scIncC 8 1 (by decide))⟩⟩, ⟨(sz.scPropC 8 1 (by decide)), ⟨(sz.scIncC 8 2 (by decide)), (sz.scPropC 8 2 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.scPropC 9 1 (by decide)), (sz.scIncC 9 2 (by decide))⟩, ⟨(sz.scPropC 9 2 (by decide)), ⟨(sz.scIncC 10 2 (by decide)), (sz.scIncC 10 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 11 2 (by decide)), ⟨(sz.scIncC 11 4 (by decide)), (sz.scPropC 12 2 (by decide))⟩⟩, ⟨(sz.scPropC 12 4 (by decide)), ⟨(sz.scIncC 13 3 (by decide)), (sz.scPropC 13 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 14 4 (by decide)), ⟨(sz.scCapC 14 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩, ⟨(sz.scPropC 16 4 (by decide)), ⟨(sz.scPropC 17 4 (by decide)), (sz.scPropC 18 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 19 4 (by decide)), ⟨(sz.scCapC 20 (by decide)), extraU0⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 40, 46] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed32Bank.Shared0


namespace Packed32Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3678167a033d0e9e069e814f6193c093d009e878f038f40c7b868f028f4047a1c3c0c3d021ec1078007a1fdd07ee03eef0dee05ee80f743bb81bba05dd86770277403ba1edc0eddc0db835ba0add016e0e6e8337604dc18dd046e803707d77c1eb80eba1b5d05ae01ae875760d5c055d0cae8257005743cbb83970197434ba0a5c025d0e2ec18b808ba185d042e002ef0fce07ce81e743738173a039d8767036740b3a199c099dc03383d3a0e9d034e0d4e82a76029c1c9d064e812706277e089c009d0f8e83c701c74363b058e018e874741a380a3a191dc1238023a1e1d070e030e868760a1c021d0e0e8307010778207000743fda0fec07ed0df6c17d807da1ded06f602f6e19ec09ed00f687bb03bb40ddb0d76057680bb439d819dbe04ec18ed0476803b07db41edb03b60db682db406d83ada0d6dc0ad832da096d00b60f36839b6066c1a6d0536809b071b7831b011b430da086c006d0fd6c1f580f5a1bad05d601d6e1dac0dad02d6866b026b4035b0f56075681ab43558155bf80ab072b4195a04ac18ad0456c01583e5a0f2d03960d9682cb701960e96834b40a58325a092d804b078b41c5a062c1a2de0a2c022d0e16830b010b4105b00160fe683f340f98379b82f300f343b9a0dcc05cd0ce6c1398039a1ecd07660366f86b302b34059a1ccc0ccd0266c3198119a00cd0fa607a681d370da605a680d343a981a9a054d865302534029a1e4c0e4de064c1a4d0526809307134189b02260426801343f181f1b81e306e34171a038c1d8d06c6c0b18331a098d00c60f46fc1d180d1a1a8d05460146872360c8c048d0c468223002343e1b83c301c34361a0b0c030d0e86c1a180a1a190d04860086f0f060706818343418141a020d870303034081a080c000dc3fe81fea07f50dfa05fa80fd61df40df502fa867d027d7c03e83dea0ef5037a0d7a82bd602f41cf5067a813d063d411eb803d07dd41eea07741b7505bac06e83aea0d7502ba0cbaf04ba00ba879d41ce80cea1a75829d009d438ea0c740475c30e810ea00750fda07da81ed61bb40bb501da876d036d7f816d066d4136a01b41eb5075ac0d68356a0ab5015a0e5a832d7025a0c5a822d401683e6a0f3581cd06cd4166a03341d35e0d3405350c9a824d004d43c6b071a031a868d41468046b870d030d4086a083400350feac1fa80faa1bd505ea01eaf8775037540baa19d409d500eac3da81daa06d50d6a056a80b570e6a066a8135431a811aa00d587d503d540eaa1b540b55e03541d5506aa81550655412ab00aa0f2a839540ca834ab82950095438aa0c540455042ac00a83f2a0f9503ca0dcafc1728072a1d9506ca02ca86656099401950f4a83a501a54352b82a500a54392a0c9404950c4ac1128012a1f15078a038af0d8a058a80c543a281a2a0515864502454022a1e140e15c0c28342a0a15010a0e0a8305604140815000a87f903f97c0fc837ca0be501f20ef28379605e419e504f2807907b941dcb81b906b9415ca02e41ce50672c09c831ca08e500720fb2f07b203b286d9416c806ca1d6583590159432ca09640165c3cc81cca06650d320532809961c640c650232861902197f00320fd283e940f48374a0ba580e9076941b4a05a419a504d2e01a41ea5075281a906a94154b01520e52832940948314bc1148014a1f250792039286c960b2403250e928349014970c920492804943c481c4a0625868902894044a1c240c25f02120412800943f881f8a07c586f102f14078a1dc40dc502e2e19c409c500e287b103b140d8b0d62056280b143988198bc0988318a08c500620fa283d1607441b4505a280d10751706a202a2865141288028a1e45839101914348a0a440245f871103114088a084400450fc2c1f080f0a1b8505c201c28761706c202c2866141308030a1e8583a101a14350a0a840285e1c840c850242862102214010b0f82078281c143608160b80c1074141a0a050419050482c02083c0a0e0503020d02f828100814380a0c0404050402c00083ff20ff903fc0dfc82fe701fc0efc837e40bf033f209f9807e07be41df206f81af9e0af802f90e7c833e013e431f3047c007c87de41ef00ef386de02de406f21d780d7902bcc32f012f201790f3c073cff819e069e414f202781c79063cc08f030f20879003c0fdc83ee703dc0ddc82ee407703b720db9816e066e4137201b81eb9e0eb806b90d5c82ae00ae43973065c025c862e41170017387ce03ce40e721b380b39019cc3a701a7205390c9c049cf804e078e41c7206381a39051cc047038720c39021c041c800e70fec07ec81f6437b017b203d98776037640bb219d809d9e01d81ed9076c81b606b6415b3016c0e6c8336409b031b38236003643eb20f5807590dacc16b006b21d5906ac02acfc32b012b201590f2c072c819661a580a59012c87160316408b386160216400b21f980f9903ccc3730173203990ecc06ccf02cc0ccc8266403303d320e9981a606a64153202981c99c193009321899044c004c87c660f1807190d8c82c600c67c3a301a3205190c8c048c804661e180e19030c86860286404338706030640832081800190ff4c1fd00fd21be905f401f4f0ef406f4817a433d013d201e987ba03ba40dd21ae80ae9c05d039d20ce902740c74823a600e81f6907b481da06da7f05b401b4875a41ad00ad21969825a005a43cd20e6806690d34e0a6802690e34831a011a430d30434003487ea41f500f53c3750175203a90ed406d4816a619a809a900d487aa03aa703540d5482aa4055039520ca9812a062a4115200a81f29f0794039486ca4165006521d29834a014a43252092801290f14e0e2806290d14828a008a4385306140214820a400503f93c1f900f921bc905e401e4877260dc805c90ce48272007270f64076481b243590159202c9873203324099218c808c9f803207d241e9207481b4905a4c06903a920d4902a40ca48252700a40f24839240c9034920a49809207124189204480849e00481f8907c481e206e24171301c40ec4836240b1033138262006243d120e8806890d44c151005121c8906440244f86220222401121f080f090384c3610161203090e840684814270c840484804243c101c12060986820282404121c080c09e04080809000487fc03fc40fe30df805f880fc43be01be3817c067c413e201f01ef10778c0de035e20af101780e78ff06780278863c411e001e21f7183dc01dc436e20b7003710eb8e0d7005710cb8825c005c43ce307380338869c414e004e3c38e018e204710c380438801c61fb00fb103d886ec02ec701d80ed8836c40b60336209b1806c07ac41d6206b01ab1f05580158872c41960096218b1822c002c43e620f3007310d98e0b3003310e98834c014c4326304980098878c41c600c63c3460146202310e180618810c6083000310fe883f401f470de805e880f443ba01ba205d186740274403a21ed00ed1f81b406b4415a202d01cd10668c09a031a208d100680fa883d4703a80da882d4406a03aa20d5181540654412a201501e51e0e5006510d2882940094438a3062802288214400a03f2383e401e4437220b9003910ec8c1b200b22199104c800c8f87a403a440d221a900a910148c3920192204910c480448802470f88078881c443620162203118744034440a2219100911e01101e110708818406844142301080e088304408201023800407f841fc207e01be105f0c07c03bc20de102f00cf0fe09e001e10f7083b801b8435c3057001708738419c009c218e1c11c001c21f6107b003b086d860b6003610eb083580158786580258402c21e600e610330c34c014c202610e300630e046018610430801807e841f4303d00dd082e8407403b43e0da005a10cd08268006843d430750035086a84154005421ca1c1940094218a10450005087c860f2007210d9082c800c878748034840a42192009210090c3c401c4206210d100510e02201c21061081080208400430fe007e081f0437801783f01e00ee0837040b80338209c1807007b041d8206c01ac10560e02c01cc10660813006304118300600fa083d040e803683c168006821d4106a002a086506094001410f208390019070d200520809043880188204418210001043f020f800781f0dc005c080e043b001b02058186600260403021e800e81c0d0035020a8101400e4083206048018810440802007c0783c001c0436020b0003010e80c1a000a02190104800080e1e000e01030086800280404030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc3b14c849d263a5a31710582825c4151123498bc2875227a931fad0ea44b5263c9608cb140449526100216610f3087a0262931fa90ac282ee27c9314e30f228e6226c9315030f4287962749316ed0fd68b6226493091304138289c478209db0bed87e9c12ce0a130b098558c46812f898ade89bc26f1316ed12c4877ac150617b305d5828d27b1317db0b534b6263dda2c110b76496267d121e129cc4caf44129a14f9050a85ba27d1334891770827b469122b910576877ac2f660bab060d8bc22691309ed04ad8556c10e60a730bd58586c5e1323b1051a4dc26116a323104c34ec26142624090b094cc2613960c789184cae443d16087304ad4d4263ace34109284cb8842e8539098ab685d94164616130fd38219c13b61ddb0fa38731c2f8e0b750f5685432581317b50ba14d0263cea1f509204c2c8c2ec61d9c9404c2c643ab13009865385a9c13b617db0b338319c46413bf18ba685334153d33f18aca826542eca383096f8c7d0c6be317430b018c90273e308f1048987f34105a0c4c9f78c20ec14cd2ef184338776c3c0d26f184de8587275e31f710f0982c142e0a39e09e78c228c13a52cf18bc287e147bc124f1858287f1271e317050b964a3c63a52161c9878c54a412c920f184fa82d4a7ee317b516184bdc618ea159504ca8759470612b7184c382e1c13b6083b0b338299c454125718fd6827c272e30cad04e94a5c614e60c0a98b8c284413da1e130582874b43f8a1f85058987ff416a617990aae8588a68e3174d051b491c62f6a28709c38c31d444a128718aca826542eca1fe50ece4bec6130e0b8704ed820ec2cce0a67119048ec61906161c9ed8c27b43c260aed0a9682c4c15061f85046c88e0418661e3d0b3149ac640820a669d58c88c4151d2ab1860087d843ac215409e58c78ac3f892cb18bf282a5269631f710f09878b4125a3d3104f8898c43c160bd30bd987fcc3f3617710afa8578a7a631f710f098592410da0b71058989e843fe5213194188fb427c631d191718c5aa43b3936318f6e876724c631f7115688784a54631ddb04fd4c8c613b615469118c5ed45ea22c318bf282652686337611ec88746270630c150ece4a0c63b0e17870bed828ec2d4e08fb1c7049f4617fa17c305a94af4611c609830b9948f463e0a0b529ee8c200413da1da50aba4974618021e9504ea821842f8215409f68c73342b2a0c010e668c34275a30b650aa04ab463c5a092d1cf048b46130e1d871668c276c2fb616670b538d54251a315951868ccb8441a31f650aa04fd462f661ff297a8c261c3b0e09db0bed8599c2d4e284091a8c5ac43d013d518bed8761a5aa317db0bbd4d5463e863c410ba14e5466ec21d191e288fe443e7a2e518f4a827743b3926518be08814274a31dc90f888734264a31ccd1128c55942b293c5186008dd843a323f910f4a85ad4144220518ed0855027f230c010ff2820544f231d9d0ad48550257231e130459832cc16253d91860085aa4155225918ece873a42a81299186008dd843a3208e91748c7aa42a81369186008238416c215409548c7b344821329184f68784c2fda1fed05894d246180229810f13828ec3ec21d61061d855025e231f710bb882dc411122b118b24827c266231f710f0987eb42f5a351184f882cb416253911843a8a10252231edb05ed830ec13b617db051d8329c12ce1e2714204c84612fa087d0ece4f046400215409608c5eb47bc134118bda8a10248230c3b158087b6c17b609db0bed87e9c12ce232093f0c7e9c14253be18bd185e3257c309db04dd4cf86175a1dad1ef0c7dc43c261d2d0a968e78613e20b130585855cc16b53ee18a88874225dc3152d05894db861226156d1d104eb8612a62ae185e982c4a65c309950aca8585466412ce18bd987daa69c31d7b06538e3863e8628e18ba18dd843a320add0f9e876726ec31e390a8c49d863ca60c029db0c26542b2a17430fa185cf439ba1d9c9ab0c276c194d2561865385a9c13b617db04138599c18ce28209b30c7b6c17b60c3b1530c276c2fb60a3b1e30c7e9c12ce1e27115049186125a1e2d1430c27c410da0b129030c7dc42d921ec904f84de862f5a0b1293d0c5ecc3cb53ba18489858cc2a66164c91d0c79cc14b53da185b587f1410e6162a92d0c21cc16d539a18bed876ea53431e130406875ac16d617b304398796c10b60b130ad18578a45433f2104894f286130e2ca184ed8599a69431f650aca492863a8a1e6d05644a2862c260a1305918e3027e43161305098558c16c60a53049187672664317650ece48c861226161305098548c1646392192a08294a524309130a9182b4c11193e2198108244a5c431613050982c8c76813a218e8685c3429a61eac9110c7f147843178504f84b0863a1215410edd85f6c17b5282198608244a60430ca70b538276c2fb6166706338ef062c260a130a91893024783091304138289c13b617db065387e9c12ce15430b098284c2a463f409360c244c194e16a704ed85f6c104e166706338ad024983156305294e30616c61d9c9460c580c3b3930c185098bd047e83163305294bd062c260a1304918ed06167a1d9c95a0c584c7a82234184698294a7a8316130509853744a8309630ece4e50613761dbb04ed85f6c194e0a271fc087d0a4c831dad05894e9063c5a0b129520c5ecc3bd532418ac1876724483159104f84f1061226160304818ea02488308bb0a684e1063f221d089420c7d0c7f0217429020c20ec170d3f818ac18244c3b3a0a0305c18294a57030b8304818294a470315850fd4823625b031f430ba18780c73031d830ece4a6062afa0c7d0ece4860612261f430ba18780c2a063a818ece8260c14a53281847885cec3b760c870b538534439a21f430b88821643a1208c90f524dc0618020aa90b548e00256030a3b0f134cc0610021f71051782cbc3d0209f106398a40614e6150a9880c30043af60b7b04ed8776c3db614fb04fd8550411321d11062c4b00612261eb30ad98294a70031d9d1400c550460031e271000c28ec1875) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b38958ac75ec2ef609db0bed8209c2cce16a716008e442522b152d1bd04c4562f660a730bf587bb42dda1d2d0a968f052542b1e130fff8774c3d053c158fb88784c3c161e5b14304e05619461eb8940ac54b44c8130158f768cf842dd93fe58ef18bf96176617b30fcd49f96122614dd046982a8a67cb1f710f098306c2c3617b30539877ac2a16155b10f2c7bb42dda1d2d0a968a1824dcb35a50a834eb963ee208f10516874b43f1209f104248742249cb09510f6c4e396750a0ca69472c599c12ce09db0bed8329c144e39810ba14ed9617b62b6590bc8b00266cb1cc50b6282f145acb2b911bdc8796c16b617b30ab987fcc7ccb0b0b16324b9963bd63a650bf549996119a0c8e9d32c5ecc14e60bb31132c782c18162c65840087dc42ee20b710618828c44049206584138289c13b617db0fd38259c61092ba58a6e87672674b332504f648e963ee21e0b1fe28e1e26b4b09db0fd34969613221f311c3c4a69614d21e8098d2c212c16363b050ede830626d4b1f7104f685dcc3c160c1b04f88587413221f310f72879a4154128a58f9082062614b161d0ede8fc96183617b3058d4dc9613e20b130442821143f89332593e282592464b156d040287c8c2c2608670eed8781c398e17c70f5c8a484111a0a850f564e896180a2a911b484c8963ee209ed0f18874b42e120b5504b28257410ba0be29012c7a047f8b1f3104f84bf1613da2c85060c49f163aba085d060c4af16148a09451ee248f163a7216b89ee2c74243a721531065c4971613b6082714e2c599c682131c58400827b43f9234c49762c27b410320be9062e822a2558b1e310bb84cb1614e60c5a9162c244c15a608d30a864d316100209ed0be482fa4176d30c58fc182ed43a853f4585fd8776c3ccd3745852987674768b3f3904b34ad16194e16a704ed85f6c104e1d870ece830541529294584ed87b6a628b08ad0e8448516115a1f889f22c276c104e22d09b22c261c13b608270b338b00445a122458eb3828ec2f752c458fff82e7c29fa1e8e9c22cdd843a321f691718481161226082706138289c13b61ddb0bed87bec17f609671b248294c2f0629b89cc2c7da43b3929858e8c85e1c147608fa9f42c5ed43f0617e51b848fdc2750b09db0efd4aa1613b61d7a9942c75ec450b09db0a834f2164bf229809642cec142b7a161c9242c300418420a210f5c4c2161226161305098748c4981370591828244a4e0b1f190e6c4ec1613da0c19041e82fa2460b16330a99831325a0b155b15c84d4167de21f7a9282c58c4151139058ee082ad42d4215409082c244c580a0a530b338259c13b617db06538289c648217429602c2e0c2e860ca704ed87e1c2a8e17951ffcc29b411692ff98ab28b2c26ff309870bf285a5277f33f7116fc8fdc459f222309efcc276c104d2df984c38d7e659422c0092fcc309c144e1ddb0bed8751c188e2ef98bca82ad26df31e470eed82a9a75f329710bf54abe6682232f9965087e9a45f33ab11fb88b3e6104e34f984ed8261a49f31f8316044e3e62f661ff305b84c3e63a92084505894fde611e20b490fa487a924ef30add045c4ede612260b230a918ea0246f309130b098284c5c4215230b198289c14a621798bed8259a7cf315c10bb88e1a416e526798489854cc2c66094c993cc7c8c2c2522798f05827c278f308f1048985f34105a150c9c3cc7dc43c16168b1ea4827c27f731703056e874626f730bb3063985ecc14e60a2b0aad8d2e27b7314e90bb185de26b733d510b53496e63f8a39b98bd9828aa537315450f6c4c6e613a60a5290dcc53a47c613eb98bc18260c13d136b9858989e843bd53ab984258292c2f660a730f2d878ac69732b910fe2492e63ffe1cfd0fbe8763a617308e90a7489e427e7317db05134bce618ee1f630a7b49ce67b120c669d9cc55842a812b3984ed82b1a66731d19119cc26a43b393d39840087dc413da1e1305d985dcc17e61e0b0b4585e2c11960bab060d8746c17361e5b056d8de6417d6081b0439855cc3e160b4b0f558566c3eb6092b132c8fd6413e20b0505448b364162617ad0fc282a0c18661fc5051a823642c7a0ca10adc858742ad21e810bfe8aba259b309ed0ffe85e6416aa0b530eae877d42c453f598400827b43c261fad0bc28f5247cb20b130b8287ff42f320b5504e0875743d0208a112c44f96613da0a83102c830ca4cb31f7104f68784c2a5a1d2d16788cc44162609f10541830cc7a922059851a82364131a20c89bccc7dc43c263a49174c8f4642b5a0aed0a96874b459e20b1304f882a0c18660a8d1ea44ba663ee21e130b1682bb43f5a17ad04f882c4c75e21ffd158c879cc2b560b550f7a85bd415120b530545855cc39b52b1986458536c41e20a889e8cc20043ee21e131fb48f6c43f5a17ad1988827c416263af10ffe8aba43d020869160c4886615f215850fe24b0664a923de90f55826ac2b561dab0439829cc3ce615730b158766c191614db0fa589d227bd309ed05aa855544b52083505a982a8412ba1e7104b282a2416560a7304454aba6100215290bcc85d2c3e961e730ab98322c3b560a890f6082d527ed308010fb88784c525217850ba287d142b0a1f851678827c414c60b13057687ff451520b550aaa820d4186a28690500820c411821db10544855c43e16386984398202a50d3080104f687ffc3d023aa912d482d4c12ba161d04b2854f43a561fbd043985c6a4b5309ed046d8536c14e61e73059585d2c12ca1d5d0bcc4eaa613da155904b482e642c3a174b04ae879cc29b60b529454c200413da09ab0ad5876ac14e61e730ab982e2c191614db0fa582a2416a617990aae888a252531f710f098eb2413e21d2d058282bb42f5a0b130ffe8f0a2445316c10f944f0a67b920a8904458322c15160a730f39855cc3b36174b0ad58736c2f320b5505a982d742c453dc984f6825c410621fc50b15821cc3b160b4b0fad85e6416a6155d0f944eb2613da1e130fd68f52415da152d058982a0c186608d9051a883263b72093d0b314bd263af6) (ReplayFast.packedGroup 6 0x1f710f09824b43c5a09f1058982114577a085b062d821cc14e617cb0f158eef6110a1fc495dec778c3d46339c91dec784c101e31c504258312c1496164b0bd9821cc14e61e730f2d85f2c3c5617eb052d8778c17c61fc312ae4d2f6100209ed1bee8a9743fda2b1d060c820643c7a1e69051e8778c3f36085b062d85ecc10e60a7305d98782c3cd61e5b05b585fac3d0216c104e0890f439da17f50606855d43f863e8c921ec7dc4125a1e2d1b5a827c4652208451fc64df76100209ed0bb78540417da21dd042d8296c10e61e730ec58592c11520c1890eec784c3bc60be30fe18fd7411520c1904258312c149617b30439829cc3cb617cb0f1585fac4ab93f5d8f098562c3b160b8b0bd9821cc14e61e5b0b1582fac3f96255d858985f4c17a61fc50e76824b411092e5d840085b041382080c9d2ecf17410012a5d84f68ae743bda3fcc9e2ec7fd417ea1ec104544917611221cd10e9d822ec13b60a3b04138599c134e2c0115f64ae76645a339d8fb8827b43c260be3114e8208c3f86092d0b0e8306c2c3617b3053982f2c1456150b0aad8dc92453b09ed0f098778c17c608230fe1858741836161b0bd9829cc3bd6155b1570873b2563b164b188e879cc3f860a5b05f14d47613da08191936878f47fc9311d8f098212c2c9617b30f398796c14b60b130f518778a443b0b110fc885502583b09bb1ab0876ec2f7617db051d8289c3ace2bec97f6c759c6aa137ed84ed8599c72213bed9caa8534257db29811aa84cfb673420a2691f6c7b6c187609db051d8329c3c4e29810fa14c7b613da084b0b2585ecc3ce60c1b052d8c6d42c3932ed8411874a479db0be3137a8306269db1f7104f68784c595a17b30ff98212c1456365505b885dc464da1e3d051e830c43f660c730439829cc2db6150b0aad827c4149216490fe2830cc54db170505894c9b67e5a08009136c200413da1ff304258d954705a0b710bb8830642c3a1f210b6089eb612361e810ab9825ca675b09ed1c1685ecc17661e0b16328282c2c161e730ab98592c2cb6252c9b56c212c2c9617b30f3982ecc455b1e0b1e56c282c58c92cad840082ecc3c162c650505879cc2c963f2d860c820642a521e690f404ecb63fda3fcc9596c5ecc14e60c1b05258316c2c3a252d901682062725b1f710f0987734179a0c1f0e768208c7dea17ea9d16c208c17c6322d8fcd8596c2f66157305d98782c4099382d84f687e6c6caa202d8f1e8778a7f9b09ed10e685ecc3fe61f9b18da858742c36091b0539855cc539925cd84f687ffc614929cd8a85825cc58c921cd84f682ecc3c160c1b1632858742c1631b51166c55cc2cb53ccd8f75827ac2f6608730ff987ecc12162c649066c28c47cf13f4d84f6886342f660bb30f058306c58ca161d05058d3d47609354d8400827b412521d290a9487ae43d020bc305d9825cc2f6615730fcd8246c4de20be29626ca13415c60c4c9226c7a045fca0be29426c7ec41499304d861885dc2409b160b16324fe363c261e5b056d830cc16253b8d8600823c42ba20bd11fba832e43dba0ba892c6c556c3d020a7306394c6363f0a0b1290c6c7ffc63493e8d8ed68ca425d1b1f830b6c4da363df215f90fc74ea3614e6096a9546c8f5429a1328d9bd0873b2451b1f830f6c4f2361802156d04d082854139a15949446c3004178217c10b5c4fc363c6a17e5053882b224e1b15951d86c5f9413992b0d8b03898343c0d230d848987b0c3b860cb89a86c32e411721fd104948d032621b09130ab68534c2d592e0d8ece85cf41529260d84ed8776c2cce0aa71efa488363cb208990f2882342681b200d0bb849036567209869c06c7f442ee1280d8b0388a1411f1200d8ff98282c2f661e73060d8592c5f892bf59b488d0c267eb17b3198448fd62fca1e949efacb00470e92df5848982e0c2b0637449cfac79644b6a1f4298fac306c666a161a9f7ac29cc18b60be29b7ac54c449e926f591d08592a75eb08d1157ac269c147608ba917ac3004174a1fa504ea4d3d63ce6164a927ac3244428938f58b3a822442ba930f584488796241eb2ca10f7d4fdd6180208f10ae882f442c1209b7160087ce42cce09db0b034d5d654ea08b892bac2a9c54620a5894bace0543b3931758f968f3c242eb08270f138276c14761d7b061d891d254eb16070f038276c3bb61edb05bd891d64e2a1d189c3ac740c18ea1f42983ac27b43ffe17bd0bae858726f6b09ed0f0982b0c2ae92bb585668c922676b1f710bb882dc410620c4904f8496d654620aa69cdac7bb46d6a16ec98dac27b43c2614c30e618578a6d6b092d0f168f052756b08890f184aad63b3a32b584138289c13b617db06538259c58020b42945ac541c3bf214f8905ac32c413e13f3584f68230c2abe161c939ac22843d013b3585d9831cc666b17b305398542c70692d358b5288f5413761dbb04ed85f6c194e0a27151a859d43a061f8305a14a8d62bde0baf0bf78767410ea1f830f0182d0a706b1ff30ef5891543dd920358fc18794411a21d3b04ed8ef5629f61dfb0f8c87b6247ab08f10ae4877243a1135d584dd82eec13b6083b0f7d85bec11321e58976ac20c413e136d58b28874224dab1d3b0f9d8276c10761667054388d5259ab0c4905b84d35617b217d904274e3563f8a1f090bb84c35662aa0c00906ac20c415621e8097aac5ecc6eab1ff30bb849d5629f61dfb13824ad562b6a16ec99aac895410012355960087a927aab0bd50ada4b5563cf615070b74853e272ab09db0e9d4a5563bb60b3a98aac7a842dd121558ed882dc27cab0a850a9887ae26cab08010ff98562c10961771112ac20643fd216c10bec822a248ab2f110b764e1563f363115062d4c1563c26162d0f76877ac2fd617b305398796c18b623958ef182f8c5b2b1ea31acac7f0c1625259586008209c3c4e09db051d874ec3af60c3b134ac734429a21519132887462452b2c0114204f2562b5a16e50ac64d256104e1e2704ed828ec5e913095848985bf43dfa1d42978ac55cc2c161770938ac30042ec2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e0705438742414a623d50bb887f442d0a08a30f52832e42c8a1d3899f5c244c2b2617131e758972c194e16a704ed85f6c3db608270bbd8dbae6d2226eb8a8c8ebae3a320c010f54826a44b213ceb98e28ab2c41d625cb06538a3ae13b609bb11ea483ae7f560b1918b582d3c4b9608f1065387a9c13b6083b04dd82a1c3a121d45064287a9262d708f10f66898ac2e861f030bc188de43f4e09db04dd8209c2cce1d0910c08dd2c109e0c4f1035c7ea416b13fab84788244c193220f31c55886ac3d9a2a91131585d0c3a662379105587e9c57c21d0890d5c23c44b960ca704ed826ec3a121d4518e58c8aa45573de10508826d416aa2ae919d24e2ae2cce09db06538972a415731cb191587b346e96262b0ba18260c46f21fa704338276c3bb61ffb04138781c3a723b790ece82e747ae6218c9315c9b0460122561195a4c8ae100216cf1415820bc77961ccd1e0582a7a505709ed0fd482fa42a720c5d0bdc89f2e2fba161c9de5c8f2c3fde230b12e548f2e7bc20a1105448e72c4b970b830ba14e72e10022c0b1f454c72e2f06174306538276c29f61dfb0f8c8939255971f8f0f668aa4410020b710bb8820c43d0216b105478c92455622b7119f84dd2e3ac60a130fd38219c18ce09db0eed85f6c3cf6150705638209c3ece17270b538dbcc6aa21f431d25ce4242e052a4b8b338259c13b617db06538289c489728c10fa14e12e10021f71057087b8417313f8b8f09858ac10b628930fe24ee2e13da1e5b0aad85ecc14e6084b0b0d883cc10320c190ff3831a451e13e8b865385a9c13b617db063d879ec2a0e0ac704138599c3ece0c671db982a7c3cda1ccd0a7185ec449423e490b99853645169330b8e948306246170ca70b538276c2fb61edb0ec38aac470e1310b840087dc43f36165b0bd9855cc17661e0b0b05827c4781717711605c2dc46817083111a84902e13da1e1304258592c2f661e73060d8796c14b60b1305f18778c2f861da30b0e4b7ce3c260b130f2d85ecc13361f9b0f1182f8a7de70c190e948f3ca6de71e6d0bd88f92275e71ced0ef1826b42d4617329e79c200413da0c19040c854a418d208691e39483ce18e60a4b0b0d830643a5234729db9c7b3446412b738ba182d0c3eba17029eb9c2004180209290a9482ae43d021d310f10855027ce7080104f683064103215290e94859a414d23c7393d68587258e71783056c4d1ce13da326d0b0e4e1ce756614c69439c7b6c2a8e1541062882ad25f670c010478886cc2bc20be1060b8325c3bf217e51699896ce13b6154704138c904156921b39c998aacc13b61ecf0efc8b4ca75672b390f264aace726609db053d8581c194e0ba91c59492ce18762ab09c59cb4cc2d7217250452877e43a720c07050385f6c107609670b138a60468212d33853d8581c17521eb89c99c30043db61f870aa38209c2a8217950ece831443c2a1583055a488ce3ee2081906258592c10e61e7305a582bac2b360a0b0b968788c2caa0a550e94876642e322cd5046c4b74e100209ed0f0987ffc608632ed16218b94c2f920829057382404638a084b06258292c2c9617b30439829cc3ce61e5b0e7982d2c15361e2b0bf58296c3bc60be30fe182c4c2fa60bd30fe2873b4160a162d0401878443b312e53840087dc413da3393054085b446eaa17b3060d85874563a08190f1e89a8c3bc520538b0e82c4c2c360a730aad49e4e13da1deb159685faa6727080104f68784c404615a50ed28245c2e02081d1d5187f0c66c62fe31a898c24c39da1deb0bf585ecc14e61e5b062d82c4c512717d30ef14c24e3ee21e13041982c4c3cb60b5b0bd9855cc3ad60b0b0bfa8b44e186209f09a89c784c58261ced13098778c17a60b131d78896e43cb526138fcd8316c2f660a731e0a878ac49e12c138fb8877ac103617b30ab98782c12563fe39278827c25fc71f710f09853c45ec620e30bd985e2c11961e5b1e0a82c4c39da17eb040d829cc2ae60c0b05258316c12560c19040c8778c3f8a1dd30ad182a6416e21d691871c31243eb120e38ef58f4c439d92f638fb88784c2a9208451b5c873b266c71e130496858b42bea296305898e58e5eaa1e5a94b1c7dc43c2626a30ef182f4c2fa61dd30ad18f18c13e22f550f054f18e68c63863040c4d18e40c60c191c31c592c3ce60a0b0bb84818e5eaa178b0465875a47b461fc50f15829cc181617709ed1c7dc43ffe0a990fac831242b220b710605829cc14d617eb15aa49a8e5e2a165a9d51c7dc43c261fff05f187e6c10b60c5b052d8596c2f6608730539879cc2ae61e0b0bc58232c3cb60b6b0f15829ac2fd6164b0b0582fd4183208190496878b42c5a36b504f882c4c2dda084505b887f1411620c49054c875a43eb20a830ada4808e10021f7104f68784c3ffe3e43158e820646a3a1e3d0b34828f418d21e69057087b8415e21de30fcd8216c18b6165b0bd9821cc14e6157305f9820ac3cb60adb05a582a6c3c5617eb0b058d50c2a2631430b168200c1732174510a1830ca6a871e130589831142e0a1fc498a1c73b442871dad10aa4f90e13da161d060d85ecc3fe61f9b05f188a742bea17709621c27b4183a0a1d042b82adc7659304391de8de0c10ae0ab71a5e4de0e10021f7104f68aa0c2da209d10f008d7f410b60a5b0439879cc3b160b6b0b25830645bfa080d0eae822a2550708010fb8827b43c2639fd0440858043a021cf11afe87e6c10b60c5b052d8596c2f6608730539879cc2ae6178b0f358306c3cb61d8b0be582dac3c5617eb0b258582c1832081916fe8800c3c5a0b131efe822143f8a1f8505c2875a2400709ed0e7688ff42c3a1d5d05fa855d43d1a0b7091fec27b47bfb15ed04544b7f6104608a89afec2f8c104621dc9cfec27b46fba2afd0bd98212c3f3608190ef1878f467392afd8f0982ecc3c161e6b0f2d8c9f461fa0be315de8d65261fb0801042d8316c14b608730539879cc16d617eb0b25873b41832081918be87a043cd22b9c98bec20043c2616c104e085fd4181a15750fe18990264fb) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17b30ab987fcc16162c0f0bbb823dc641f177105b8832c45a252c0f840087dc42ee20b7116328207c2d620cb11ebd4bfde47aa1cd10a68831442ca23ee10aa048fde29a217350f4a4b7de2d120b309afbc300411e223d51d288734429a2221d0e844bbde3db60bdb04ed85f6c194e09671aa848bde75d637609e7bcc2e418012cf784da856b429d924f785ce857741252218c987bc20043ee22db711bb8f5dc2da216f10e9b82adc6fad237784028795a7aef35770402856ba6aef29770f0783014406d297790bb8201416bd217784028f1da7cef1743148d87d0a6cef0c01065385a9c13b617db0f6d8beda78ef1cdf1bdc8ae443cb60b5b0bd9855cc3fe60b0b1fbd4bede104e1d870aca826543aca0b650ece858542a812db7935b8747c2b5e1e570adb8783c39be0b5f16b24bade2e862b810fa149ade63ae27d71b1b8aac415a214e70eab85b5c2e6e1eb7185b4a2de66ae0912985bcdee457221e5b05ad85ecc2ae61ff3058588cda666f09031fa048cde58ca083715584b4de3e860ca70b538958413b617db195a8599c18ce25969b1bc738439ce1ee70b0b8765c14ae2d65044b4b0de3f4e0c6704ed85f6c2cce16a71a08480de13ee080f1d5c8c7126faf396315c849f5e3db60c3b11f68276c14760ca70fd38789c2e861613186b8284a63af3b5705028285c15ae0a770f9787abc5aca092e996bc584c14262d970ec385f6c2d4e38d78ba187d0c61af0b3d15d24835e180237610e8c87aa410c215409dabc244c6cae335784138289c13b617db065387e9c12ce29578ba187d0c2c260a1304698fd026caf319704ed8599c70ae0c67053385f6c107616a705c38ed8270af161305098a0845b2e35b90ba14be5e3ffe1f5f0bcb822dc2fee0caf0f2f8b5943c3d2d978aca8ea5c1329259784898584c652e0a1298cbc261c3f4e159504ca8584c14263a978b6e822f43b3932978b918748c72413c978fff85dd4482e1f97065b82abc173e14df0f66820146e2f2a91155887c8c2c261fa705338276c1076082705c38f6ea722f3a2516338276c104e22169f0bc7ffc14c23c171548895243b1e2a67110bcbec47b753c178fff830144a921d8e920bcbf9c3a2e15d70517831bc588e1cee97f3cb79c140a16170b6b874bc588e15ae91f3c5f74107a17b896f3c879c3e5e099f1b0382d7a53cf17431e4d87d0a43cf08010fb88b39c2da21ed1055b8ae4465cf1e5b1173c5ecc3fe61d709673c3004458e0a6115d38255c3cae1daf0b2f876dc3c1e1cdf1bdc895243f1e1ff91fd38a99c69c209db04dd88f54680e16a704d385f6c1476177b045d89a5254cf0a2712ca8899e2fb61dbb11ea4b19e18021d7b04c3854642b2a09950430883427f4f1edb061d8276c14761e271a704ae9e12261ecd1c5385a5c132e1537057b8217c192625c71bdc85d0c3e8634a719538276c404e24a69953c7b6c104e2e2113588f6ea694f0c051253c95243d1d38a7840087dc4524e1ce10b7087b8429ce0a17042b8971c57221e5b04ad85ecc10e61d4b0a658d7ea524f091313038785c3dae0a770f5782a4c6f7225c71e138889e180a2c269e13cd09c584f254905874d09e2e861f4310138276c3db63e869013c30043af609870593874642a32387104ca82b743e7a08611b8085c0a4b8f0ca714a288bea538f0c010e9d8261c29a2159504ca87d94174215409563c755c4a921f569163c300411e23a470ae885f44141216090ef8876dc7e8f1ecd04028dd1e1226156d131585d0c3e8623790fd38219c13b61ddb04138599c398e17c71aa88ede4161a0ad30f564e91e5d0e0a570f578217c39be2c478f668911a688f08b104f84911e100a262b12c385d0a608f08010fff8782c2a1617b305398212c1636218d0639876f42d8228a50f404961e100a2a9111bc87e9c13b63e8784138bcea5d0f08f115c88eae46f721e5b04ad8556c3ab60b5b0bd9821cc14e61e730ab987fcc2e161d4b0a9585aac299615cb047585b2c12d6161b0aa582aac161609751c0387824121209571b03c7b344c0f08051d03c98ac2e863c0711bc4881e15ba0ba89e03c7e9c13b6340784138599c50813807840087dc451f616e10f708285c2d2e1e570f668d7ec67f70ca704ed87b6c556222fa9afdc244c2e861f430f81877f43eb2384b0ff382f9c2f0615030f018a39414a522fb865385a9c13b617db127dc209c3b0e3dba947dcb5ec100a1e0f1fbdc20043ee20b710bb8877e4105e0ab104588f5ee5daa1e8096bdcacec5a76207b04138789c13b60a3b04c387e9c18762a7b0f668c9e254f70c0113dd8aac42b2a09950fb28550416e20a15065882a7a40f721bb0ed78b6ec677627bb8e6682a7c57770cb105b84ceee55622f511eddca34418012dbb8f6d82f6c13b617db06538259c508121bb8f668aaec2e862f3b17108d6943db52abb8b53898ac2fb60c6705098ec24514216a30f67854bc2b623f3b85d682e325e77174317108299c10763a3a959dc7dc413e20b09191d8b4ee2cbe1ecd17ed85d0c5bb62e210fd38299c13b6083b0f6d8e8ee170e2ab114384c8ee11e2091319f58d96c3d9a315b0f028241414ee0a931ded8bf6e2d4e17db06338c9e277b717430fa187c0c3bfa39db16edc209c13b61fa7193c4e76e5c421fa704338299c13b61ddb041d87b6c2a0e17270fbd82e1c72b61e2f1ef08fd6c161e2bf51b48884c474953f5b9a4d8293c16321e0316c0876742e9e0b3d0f9e82d642ef21fa90f674e56e2aca160317064c56e4c56174311bc897143f4d365b8489876bc3c1e211b0ba187d0c3bfa231b1acd8289c3c4e17db051d8259c18760a5304818540c3fde0b4f1ef08d26c55962ab112ca4d66e6822166704b38276c2fb6098705ed8cc6c5596371b0ff78f78469360b4f1e4dc540c3c062df49a4dc27b4455620f3050882e542f321d55062e8c3c26e371565152585cf455621e94998dcda4469c1231b91ea876ec2f7617db051d8289c6a11291b84818580c5be9211b84788244c194e0aa70f538276c3bb6083b04dd87fec2cce) (ReplayFast.packedGroup 6 0x774184818ddfaae8316850e91832e28e831e130b8282c141626172d1d1f5cd062cb643410ab98582a86832bbb18855f506d30262812ec088a54ea8316671caa93a02ca831db3047e87f8af2831fa706338276c2fb61edb04dd85cec9e014141858987a8c2c395e41a3208a642dc831d2511ea826ec13b616073120519063db60bdb04ed85f6c3a761dbb11ea8d2fac4830c1b0bd987fccd7015c418fcd951042f660b05113c5510618b64841053987b24796158418fc18794477a948418fb887e6c18b617b305398782c3c562061111053e063af6177b04ed85f6c3db609bb0b9d88c3ad703380d118652e062c8e6d810f2354e0611e2091305998732416895d81853e96202db0309db0eed82a9cb50155818e9d822ec13b60a3b04d396a02d303082705138789c13b617db051d874ec3b760c3b2a4053a0612ce1d670bed828ec17b617bb2a4056a06104e1667160099202e5031d251aea88f52c5030ca704d38276c14761edb04dd822eca903271511875920616861f430e9e962063afa1d9cb440c209c144e1e2704ed85f6c14761d3b0edd830ec9e0327151afb5dc0618021fff0614828a42c521ff705bb87edc10ee08910f288740c3f0616590b6c8ea143df575018efd87b62aa031f193280c7944451945018f098212c2c9617b30f398796c14b60be30ef18568c17460b130be18c7b2ec03287f04895580610c20ab4b300c74243e2208d0bd00c7894164a08a50b5289b5411a1520191bf8593ac4031e3d0b0e508063a4608b8be00c8c3415720c8505d453006120e083b0a935500610021e1317ff920041626163112c65200610021e1311ff876b43fc2258d05894bffe3ee22aff0f0949ffe2f520c609dffcdbfc3ee12bff8516873b267ff0b91046c48ffe3ee21e130ed682eb416261e5b05ad85ecc2ae6170b058588eba6dff1e0b0b458ebfe3a9209f0957fc76b4175a39e0917fc2f0c17c53cff8b24831b259ff080105d98232c3d0208690bac4c3fe4f263f1e907fc740c11223af505a14ddfe2d0a317493bfc784c717e086d153687f1246ff1d030448827542c8e1e4704a38276c3bb60a3b04dd853ec167615fb11ea8f2fa54ff20f30e94829cc1832150b135f4d1fe3ca209d8923fc7fcc1096213e943fc26cc2d660a52903fcde0c65da33ad1f214defe3d4a0cb90b3c874e2577f09130fff8fbcc7ce61ccf05e7829143d4a1d050b4287f1414a638bf0ae9831124d7f084b0b2585ecc3ce60bb31e564f2fe11220c8511064d2fe39a20b1112ef4e2fe3ee20a490f248552458be1cec979fc20043ee21e130524827c4111208310e7687a04106616b106364e4fe573e330a949fc27cc3fe62ac4909fc2064543e0c18971fc244c2c0609031ba24e8fe3ee20c1b0b0d85ecc14e61deb0a85889bc39d9383f8fb88306c2c3617b30539828ac2a16222093efcb7d455693bdf84788244c2ada17890f6985ab25bbf0b05049682a224bbf0c0104788e94429a20c510b288b0825dbf14d10e688314475bf0b110aa04ab7e5082174304138e50413b61d3b11874937e3ee21e1310798ee2c14e60b130a85878ac3f0a3fe29dafc580c3e852b5f8fb887fcc3bd61ced0bb882dc410622b109cafc306c2c36091b0bd9829cc2ae609f30ff98542c12e6325f8fb885dc458ca3ab4962fc7dc43c261d6d0496878b461f209f0902fc7dc43c260b130b9685f4c19121fc495cfc7dc43c26084b06258292c2c9617b30439829cc3ce61e5b0575878ac2fd60a5b05f18778c2f860b1305e985f4c39da1fc5064485cb2513f09ed0eae8257479d93f1f8fb88784c10960a4b0b258c7b42f660a730f398c4743dd61e2b052d8544c17c6240b1f0fc554c12a61fc50e768e87e2a920c6c950fcdcbc1001321f960f87dc2443f0873040582dc2583f1e0b0fb58c07c13e1381f8bed8319a503f08890b964c07e19623f3a900fc28c42ee2080d1bf7c9684101527ef8496830c43fe92bef8b098e35c142523ef85d9831cc2f660a730ef58556c53df1eed153785bb243df0c1b0b0d85ecc14e61deb1d77c556c55df1eed0b7687dc43c261dad05d68d44249df161305868219c61df1ddb0e63483be3a061f431b7c8e3d26edf1ddb0b1d49dbe3ee2094905c84adbe10021f7104f8895bc3c1617211c7c495be3ee20b9104f885bcc10e6090a9f37c561440d52e6f8fb88784c572221e49d37c29cc5a092a6f8fb8891843c25226f8436827c278df2b910f768ae44662216ec9c37c54e43f71286f8fb882ecc18e617b30539877ac2a161eed0b76874b44ae123af8544827c27b5f262b145b85d0c445e35509cd7c5b34455e166715258276c16c627e09b57c2acc665e1fc51cdc8306a655f3e4504c348abe2d9a28b7115089ce457d924af861d8ac045ded28af841387672615f080105ac87d643e420b909b97c2dc42ee21f210b6087a02665f2f8904f648cbe159a3e2119248a2844a5f37ed0fd34e4be2d820c189497c8f9c13d9312f8ef58f0bc2fd53e2f8b60878c25c5f3b5713eb8aac24c5f28b7131585d0c4302222f997c88de2785f17b3053982ecc1816344e9c17c27b43a520c190bce856627f9f2c1d17e7cd7dc6f9f1d3b045d8276c147608270b338269c6aa12dcf85ac87d6410d20b909ce7c21a43d0129cf91c78d382639f162d167b4873e4d9e1d1f0f078737c5ac926cf84f68784c3ffe16cd1a878287429861cc3056185b0c14ae1eb70f57877b43fda091f044f8d53c4e1e2e4f0ede83014431e0b8e9aa7c7dc417660c730bd9829cc3fe6150b19074b93e3ffe270f0ede8863c171e344f1627853847f4d2c4f9b488c13a689f08010bb882dc4146223509827c7fcc2f6609cb1ec785f3c5b1e29911a4a875ec471f09db14e24f63e3d621fb896c7c329c2d4e09db0bed8209c2ef62d0e90c7c20047e1e1ff304058282c2f6608730f3987dac16d6164b040c830645cba1e810b58832842f193f0f963285dc4608e0b709387c2c6c113617b30f3988ab2461f0c0117fb823c25a1f3691117b4d43e3ee237b915c88796c16b6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x53f18e9d85cec13b617db0f6d893eadbe31e612bb8537c62fb6173abaf8c74ec117609db051d87b6c2cce09a716008ab7ae3e31cd10a6885c4418a27ef18b2895bc2bde30c0104ca891c4102a2800ab78c3004584208f0a378c30043a76173b045d8276c2fb60a3b0f6d8209c2cce1d8704d39bdc4132a3095114a82054136e1540ac78c74ec117609db051d8209c2cce09a714c088a52bee31ccd1dfc5bdc618020ba50bd287a52aee308010f099e9c4665e0be30fcd8216c18b60a5b1c2a85ecc10e60a730f3982ecc3c16168b0f2585a6c3cb61d8b0fad85fac2c961e810e9085484124217e925d8936c439da08a93198919c6631a2612bd38c20043c261fff060d8286c2c36091b19f285ecc10e60a730ab9877ac3f36175b0f458532c3d36150b04a58556c12e60be30af187a04137a1de90a908248497621ced21d882f4c163216830bac52ec63ee21d6d0e968b3c475fd43b18f09873b4c6622ae0b6d8c2a1415214db184f687ffc2bda1d29058c8b52459fe1f850b41526c6139208010fb8918c4665e09bd0ade8306c1436161b048d85ecc10e60a730ab9875cc3fe6170b051585aac3bd6099b0fcd827ac2a160cab0aad825cc172a09393ae8821dc7f9a177105b887f442e622f3f0fe2874143e1209f1149f822c42d820c772a98877e42bc61f390b518a032c66317050ffe82d4afa63162d0b3282fd439da168d0aba554c63c2661310f1182c4c2c5a16651d1f820442c6215c0b098c20043c26152d0aa98794c707e0811054487b043aa9463196e9930c4a7a15a31840087e6c14b617b30f3982ecc2c960c19040c82ca4739d4c31a81887e6c14b6165b0bd9879cc2ae60bb30b258582c427d503184f682f8c3bc60bc30aae85a8c1832200d228085dc416e20c770fe885cc43bf2280d055c54f464f263f1f060c82064ada20877041c9d7463f065ee12228879445d1a1dfb05fd85fec13b61ddb051d8329c108e1747127c85e542e2a0ab4ab68c200413da1e130634821a42c3a0c1b0b0d8246c2f660a730ab985aac13361f9b0655825cc17c60b950f408270415821e230a968794c3aa960d185bb95d441272775136885bd46ba220a6136285dd4614c27b50aba8c57642fb20bd93b805ed46100209ed0fff9b1442d921ec90a62881843c16090b0a8582c2c127244510bd9821cc14e615732028821dc10d61ceb0ef587e6c2996161b05ad856d417c61de33928858743c7a0c3d046c82484e78172518f098208c2f86172d058982f4c11d96c51849c90144a8a1745191ea87342a8a34f91043b911463ca22e8d0efd82fec13b61ddb0e9d856ec5519405199978246c2ae6097312a453e46812225493ac882ecc2f661e130fff821ac3bd61f9b2930856d417c61de305e987bb412a62df2bac8c7dc413da1e130fff9524417c61de30fe1972442f66086b0ef5949842b6a0bd30f7682c4c4c62095b0aad85e141292087305398532c2c36161d0634830f411b15c9184f68784c18361e5b20a0552463ffe1f9b062d85ecc14e61e0b0f2d829ac2fd615b514f7502464a927f118f0982ecc18e617b30539828ac39d61deb0fcd8556c17c61de30be18208c1626205f05e9873b2ba2309393688de78419321d0337f0821dc17b2511104e49d8443d7a7e110fa154446164a2c01107a82962fc230aa70eed827ec11221658bb08c200413da1e131bc19ff844f263f1f060c8206418d208690b0e8306c123617b30ab985c2c13361f9b04b982f8c3d0216c105608788c2aa6095305448e0faffc3080129f0827b2dfc31f832f7082d0c194e0aa704ed8776c3bf609fb056c8209414b153e195cf830641032155d0594821a448994de184f689e4c7e3e0819063496b82f3c31fb70bec9878414e6150b10309fb82c3c3161b1997883cafdc343613b7057b863c4a2c011fa282b62edc309ed397089e4c7e3e351d2d70c5874d5c30c1b0bd9889b2e5c3332f04de8306c1436161b048d8ff342f6608730539855cc3fe61ceb0ef5827ac2a16155b04b985dc416e24741179f8dabadec3612135b08b004cb8157619079829cc2a16206121b098d82d6c309a73710828ec2ca22440b1b0cc3fc7de543618ade8cbb4727d5d6186008244cc24234bf23208b0043a760b3b045d85bf43dfa09fd048e8276c3bb60a3b04dd8551c3c0e1e470ed38269c612a50a1055a85454102a3adf04ea549863ffe086b0ef58ad52f8c30c0105d48208446194c618600823c41226672104ce87b0c138615c3314085384697e464127c0874ec1676173b04ed8776c2fb61547056382aec3c0e1e470e638761c2b8e41a10a7e854643a3269a112e8828842aca230d059887c442b1215d4b4d0c300418862e91060083144ac0141a1b150830042ada14fd0a8c826543d2a0b650ab285d542a8209cd0ea185e842a6a154cb150c30042ada0935040a85f9429fa15410e8c8750c10420a21046a856543e1a09ccb850c8b342c1550a18600823c42ca20c510e84855043e2209d50a729f482ce43091335908294c29c26120b590c244c2d3a16fd0f7e98a0429fa1d42be90c2a8c49095d218b36832d2da4314d11d288db52ea431f830f2882ad42a8e1d4704ed8776c3a7615bb3960544863c8e16d4b090c599c904209db0e9d8e942dc4308f106538269c13b60a3b04dd822ec74a21d08b510c734452aa1e46b910c7dc42ee22c65140f508863ee21e1305898254c79fe1cecba10c784c3cd61f6b0f2d8563416261fc304ba5208611e216670eb38276c14761d3b0bdd8db5429a14fc18fc187944156a1d470ba38776c14761cfb0bfd95402e78316f30a658cffac78342c132e08329c3d4e09db041d826ec150e54c0b2e0cbadc122545c18e9d822ec13b60a3b04138599c134e5d811aa8507065dee271523608276c3a760ca71afb889146aa146c184dd8599c6bee2af51aa852b06b8821f70b960c23c43ca20945330050b062cce1d6704ed828ec110e17bb2a60c8f543d4964c184f68784c2bda1ea305898b7cc3cb6155b05ad85ecc14e615730ff9831cc7cc9) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa950f9182e1cdd733ef10b0953ae612261ec30ee185474c5721613361c8321410ce0ba90eed859eac57309130f6188c345de21612b65cc244c2dfa171f0ee78250c3ec616a71c0f8284ad17308010f1887a042be61f31110f502e63ee20bb3063985ecc14e61ff30a8582dc413e217312b1c56ce62b0e6b398e728776c3d0d73398fb890b643eee1ecd251c9d8e418ee17f9371c87fcc181617b305398782c3c5609f10bc287f143a0a1f230b09978e65de208b8b71cc5dc43fa26c38bb1cc7ea4d3b1563984588aeec18ee2f39050989b9411f14a398fb8853c43a5a54390bb887f44100a6c398f918584c5de20ab8aa1cc784c3fe6080b06058282c2f6608730539879cc17660af30f258232c3cb61f0b0ec582d2c2b361f5b0f1585fac2c9631710f76873b4d5b20b19362c82c4c3f0a1fd316e75d76610021771106a82dc28bb31f710ff9828ac71a969d984009bb642f6609f30ff98212c2ee23e2f05f45bb663ee21e0b05658272c13e208b10a9c8c522b5b3163d0ef25ab6610023171041887a0410d22ec4a16cc20043ee21e130b168b994799a1eed0e7694d643c16090b0a8585ecc10e60a730ff98532c18e6177105b88d13c14620c310b2487a0418da2b6f043487e143fa608d8a9acc7dc4c4b21ff304058302c2f660873053985a2c3cd61e5b0ec582dac3eb61e2b2b2c8ded417ea27ef05328599413e23f4d13bf822a2acb31f710f09876b4175a0b1304f888f44186208550606589663ee2177105b8830c456216c598f8288f443caa0a88aa2cc3004ca121eb504da9b7c4b992682905398542c39961fcb0f15832ac2bd617eb0aad8236c172a7e290f5e8ccbc137a15bd060d8286c3c36091b18f685ecc10e61e730ab987fcc2b161f9b0f9587b2c2ad609730af1825d42d465c9905d285e9410ca17af0fb885dc416e21731179f87f143e1209f115dd87ebc399a1e4d120682a52b9330c010fff9026418520a290b14878a413ce0b570f3b87bdc17ee1ff70b07926c281331f7104788244c3ffe421926f487814120a1e170f6b82abc125e691915588576c2ee20b710eed85cc45e7e1d070fe287c2413e208b10f67877e43ef16919840087dc42ee20b71179f87f143e1209f1149f8aeec116216c10a9787b3c17d21ccd1fb8877e42f520987114285de2843308f10f098244c3ffe1fcd04168265c2a6e0b9f050f9dfa4ffd20b1f04d182c4c2a5a43b138845ffa6399a17e51fb889034189977e98fb88aac42bb6177105b88776c2e622f3f0b6387f143e1209f115dd82c7c399a164ca6f4c200418021f71047887ffcf2d2084104f08578417c20b970fcb8595c2b0208970fef85dc416e215390fe88bcfc3f8a1d050f84827c4527e2bbb0458831243d822b5f0b6083304192e15e504ef854b43dbe1ccd0bf2822143c7e0c3f0bef832643a7e16ff0b9f873fc117e08ff055f85dfc137e1d7f05df825fc10fe0a7f063f879fc2f7e1ddf05ef856fc2eca16bf17d982ce42bbd79698600823c4c8d21dd105e885f44106e08010fb885dc416e22f3f0fe287c2413e2293f15dd822c42d820a370e6b82fa4399a17e50f26877e42f521ec7047c828ec160d6469b494824e49f5279293434cc254194e09a704ed828ec3db609bb045d9bea65562230ea7d4c200412261ec30ae18770c2a3a151f051f820fc2ffe0bff0eff857fc13fe1eff3d949daa43a821e81043482fa411521f710f09980242a5a1d2d0589827c4707e1dd30f4882a642eb176a98f0996ca42dbe163f049f854fc167e1f3f065f87afc3b7e4f290ea7980242a5a0b1304d1854e4193e15e50eef873342fca1fbf061f85f7c2cfe0aff0abf853fc3efe0b7ea794c3264e3e27109237887334193d7b298f929b902b6531f71155887b6c2ee20b7104ed87f445e7e0a7b0b039f0043f8a1df90f848d11c3f9d7929b384964a6ea122ab0b494c7ffc11be095f0f0f9f324a2925628bf14c2f8cb4623f1f060c95b44103156298fff8aac43ac21f610f6d8576c17b609db0eed85f6c298e0b2705b38751c188e09672ee485e54e21270290bf287c7ad053161b062d9e422e0531f710a858252c39961fcb0f1582c64c7921ced04d6832d4116a16910b2887c0cade21f5905848f082c793152d0e968b3c477795dc98fb88784c12260c9930f0829cc2a161e2b0bf58556c11b660090516854b43a5a2cf10589827c43f8a15d304248741414a656f10451854c4111a176505818b4cc114a3cf0be64d01249a915cc984008784c3ffe162d103f8ccbc137a15bd060d8286c2c361e1b048d8c7b42f6608730539879cc2ae6158b0eb5877ac3f36175b0a6587a6c2f36094b0aad855ac12e61ced0af1980249fe14d49860096924a29253f1394485504461e081504dd8d3e4132951498f0987ffc399a76890f8f9c424c3c20a730bf58556c11b62ee13004569263ffe1d410fb296124399a1f1f38849cd04c3c20be305398ccbc2fd6155b046d8e57cc0115849a9f885654130e09db0f6d981261376230ea024c7dc411e21e130fff83294154a1525061c8553cc3c20a730a8585fac2ab608db3004828b42a5a1d2d0b1682c4c13e21e1f0ae982124ed125a890fb2874c42b2a09870ac38276c3bb609bb043d8fb8475c976898fff873343e3e734104d18578ab5130c01364485504e5131edb061d8276c147609870f138a1c2d9130913040a83144132a09870ac38276c3bb61f870aa387c9c2cce17270bb385e5414a60ab51e788210c3c3a0b02b384c24e4f6114709a9f887342f613750925849d7c4461d4b0984dd876ec2f7609db0bed828ec194e0a270eb388a52ea130bdb15b28a442ca13385519f29e426665e0be2ac84cb74cd21309bd0ade8ff32e2131fff39a082f8c2bc6332f04de8268c18360a1b0b0d8246c2f6608730539855cc3fe61deb0b798532c13d61e9b0a858252c12e6177105b88aeec2d060b19179f8c2bad0130c0104ca8cfc417422800b004c784c876263310e76919c42bc54ff1858c82f4cfa6216830f408f9bc10d21e6305f485a3474b9) (ReplayFast.packedGroup 6 0x17b30539877ac2a16155b1e375af9613da0be335828778aa7cb09ed053287e7417e97de5982a88a72bbcb08010fb8827b43c261fff05898268c2bc6082305de85b9417ba1f8d051a8fe342e420c490fc2876429dcb1ce91bb05db9612727564ab72c24e4f25166e5849c91b96a9ca298104138289c3c4e09db0bed828ec3a761dbb061d9b39655626524a672c268c162574e58e668b2c2a9cb1e753c945939617ea1ced0fe18bffab1cb0cb115dd82eb43fe62ce10ec6583963aae59090edb5fd963ee209ed0f09853c41862092d25e285dc439da1ff30405831b42f6608730a89879ac2b363dd13bd28257414457565b13287894164a08a53b325e5965ba609bd0ade905943aae0a77057b9e4a282cb3fcd0aeb828bc18de7928a732c7584ade176658b528b0044daa09670eb385f6c14760bdb0bdd8aac48a49626592579a6947f9d7c6584f68784c17660c7304b985ecc14e615730fcd8556c1236332f05f18778c10461fc320a05fe961046161cafd2c30c45bbd6fa58bd9829cc44c977a58618824b42ee237ef0bfa5ee962b0a17850ed85ae963a9a59a521d25ce96299a1daea9d2caac4eb4963a58a668597a874b14cd0ed78597c127259291dfc5d696694233f134048289c44ce14d0acd2c53343b6d69a5849c892bc556171a58600826542b2a0a151d685fa96119a0836af52c2334112d6ea58f6d82f6c18762a9104ed85f6c14763c6131525aa96130e3df917d85ca96130e3df915b858a96119a174d040f5f296792e21cf187b5b2963fca0ab4a652c27e4ee0974a584ed85f6c104e16a716f85e2962b0e30ef0a865a2962f461fcea452c75ecd58a177aa852c740c2cb225b51c3a5fc96130e6ac50ec35bc96399a2ff8a792d5d0414a61e450eb187de28e4b1ecd3d7c5ec963f061ed91c7285d0a964b3df906535cc9670ea0ca70b538276c2fb608270bbd8afd29a4b35610ba15d4963c161e5b1e375949610ea230ea292c59d46bed79258b7c8a6443b9d6925953a87ce2924b15070e838276c3bb61d7b0aed89c5453216e25848982b34778176258f7685bb43c5a092d17ff5e8962a1617eb1d775a8962b8a3365050f85714572245850f2d82c7c2f660acd0ff98e034cb71642586398a40447dd7825851889cd2b04b1d190b108ddbc16f570258b3a93c02a04b1675344097602804b14e90ece5ff163ee21e0b11208e1e29f8b17310a7c5df163fe60c0b0bd9829cc3cb617eb15c88e6d2978b4dc518265cf163c160b0b0bd9855cc3bd60b5b15c885bb29b8b1f710ff98202c2f6608730f05879ac16d609f10aba89fbaa38b08f10a6485d242a997ec5852887422bd8b09330f525bb162f820a90a762c789ceb0a2a66ab62d37c42ef566c58ebd8b3442ef57ac58fd38319cd58b09db0bed8599c2d4e65c0b162c244c158e16671b828294ad98b232f064b533162fb20be8ba62c212cac8a0a4ab262cfc7c68e544c5840087dc43fe6084b04cd87e6c2ee20b7132a2826f4665e15bd050d8246c10e615730fc5825cc5e7e1fc522ec85c1413e2293f0f11822c43e6216c105f4875a412b25458b2a2c27b418320be30aae889b2d28b1f7104f68784c2a26152d0b8289f4439da1fc50b0e85524c48956458bd9829cc3c161e5b0bf58b9bad48b1e13058985eb47f195245bf7c87e3ac48b1da3063650916550a2754be22c5eb418655c45840087a04644a74458a90875c2a88b7ef904475911617660c730bd9829cc3bd6150b0aad8b9baa08b09851cb85811612261edb05ed8276c2fb60b6704b38294c2d0a3cf0a3c2c328c11461702adc2c27b43bc615e318da87e743c4563858ff98302c2f660a730f2d85facedf17585851d830ec4e2965858b5388a528b0b1cc50b6285714178a2b911bdc8796c16b617b30ab987fccdd0b0b0b2742c2dc49a0a1770ab42c200411661cc50b6285714178a2b911bdc8796c12b617b3043987fcc3bd61e8b167b8f78419623d490eb882644d10b17410f40522162df21eb12842c54e4177160858a9887e22810b081112825fc1617fa0c2305a95bc163b463c94a782c2d34639d770584f68ccbc5f8a68290ef182064d60b155d310052c1614220b05054454c161002332f228083064103216c114d25341610021f7115dd8d02c13e145059d82875a2f20b08011bdc87f143d020a2b05588cfd2c20b08b90e9882ea2fc0b1eb51187578164a9208cd06398dee414e61cc50a8588fbaf40b1f83056c56816398a2d64b502c21d4f6114a058eb185de2e40b0b890f4487432c40b1613050985c8c71815c0585ec85f64102e17e710228c84451421fa728028276c2a8a17833a805401612261fa704338276c3bb6166704fd8d92414a557f9986a853e2cff309130f2287d8c14a61523040952fe658e60a52b9fcc23c43a8a1e451ee250fe611e2082515e2577e6490a1d310446537e6180217b104a68b554174224a0bcfcc30042a321d190fb485da44f2151f98b098284c197a3630bf7cc21d4fa815ef98b3a9a20483814ef9843a9ebe2edf32b910f0987bb4522a16ecbd7cd81e4c8f15af98a6e8737478f14af986539eee42d4d52f98aca87d94bde142f984788244c3c0a09050ac9993e2e9f31d7b05938fee2c9f30c01117d8bcec2e86082706138276c3bb609870fd38741c2f4e159504ca8284c3eca173d0aa08285410c21fa12bdc52de63a0608911cfa54de6e8f2757905878b76c3e4622f71a828584aeaf328b71ed7898ac3e86174311bc87e9c10ce0c6705338276c3bb617db041d826ec2cce153b0b3d8781c2e761f7b11ea8ede439a222f706009b1e43f8217c10e9888c92d8f30a9111038f952e8f3271505878e81ac8f32ab13c3c511e63e5e7b08bc3ccb76c45f61743171087e9c13b632a6b03cc7b6c187609db051d8329c3f4e1e27128455ee616f216e2b3dcc74ec2e767bb984ed85f6c104e0c6714505cee6180208f104f0857843ea17db9849c8b8babb730c01047885f443be209391ba3596e611e209130be6820b43e4624eea4dcc28e44c5d71b9860082e942f4a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb870e7282a52e79b09130fca9ed34959a1fa706338276c2fb61dfb0a8387d1c158e16670b53875d43e86174304818294c2ac61d3316398ee842ef208770b98831dc3f52158505b88fd44e3e94acd84008284c2c2616a3179c82f0cc19a44cd0bb8830c4146240b90f40513363fe64dc50bd98761411620acb04e58e1bac19b1f710558829a416e20be90ff9937143a5217b30a788da92f69b1fff3fb2856d48172086b37d2829aac69b08011d9a9df143dda177105b8858b414620b770f409eb1415622f3905095253618020ba50bd287ebc152a0939305a82e1c3a466eb8bb26c30043ffe0c41052082e5c3f2e16570fbe91fd43cea28b7169b89b04a89a7e8d064b894bcc409544d844b8abe4e469444d8ea6901343df26f8d0b6687b34192e7e8d044b50136a71a1ef93bc69be3666ca45852ac65de362d9a1ecd35c6936342a3e7e8d064f5ae363ffe1e1f3f4687c7aa71b1ef90b6687b342e3e161f22c29fa329b1b688d0fbe91632ab1b16cd0f668207a8b1b1ef90b6687b34e31a17af217a5c63666ca7e8d043a87ebcadc97e8d8fb88784c3ffe36ad18978d53c941a76251a2787fcc181617b305398782c2d16178b05658272c3cb60a6b0a9c856d42b5a520d0e7687ac49219688d8fb88784c3ffe1ef90b6687b3429ee1f7722c28dab4625e354f3b128d13c3fe60c0b0bd9829cc3c16168b0bc582b2c13961e5b0535854e4941a6e0d063b87ac42b6a15ad0e7692436125a1e2d162f827c416261e4904318f63adc1b1fff04dc948342b69560d8a838741c13b61ddb06538799ccb814a0d8b169105439d9520d840087dc42b5a1ced0496827c4717e0cb112d29ff143d021529228293312d01b09ad15ff52036125a1cecb806c7ffc3fee1db30487500363ee21e1315778f1bc2dda08331d0f55fd63ffe093904af51fd63ffe09390fcb56fd63ffe0939046f52fd611e21d0904dd8276c12761d3b054887342dbeb1cd50aca537d6525e282b12e685c64705d45f5863a892baf3eb08b30e6285b14f94949f584d887522e3eb0acb04e594212c3eb08270b338965afdeb167d05be87672ddeb0c67053385f6c1076173b0b5382e1c29a217430b9a82652e5eb155b058954bd63b3a0b63209a50bd62f6a56e4be7aca284768a6e24b67ac30e4556264b4ba7acaac46bed54f5b94490152c9eb74e515a28261c2e8609db0ac18a2bae1eb0ca704d38276c14761edb04dd822ecd9c94f75860085f94e9ca39051fb851dd63f4e086706338276c3bb617db0f6d826ec2e4e173b0b539b5d63e8623d515589149429a21cd12c5a85c0ab2eb1d4d046685d34143e0b1f3d7c87c94f4e97e758eed8751abceb0c010b5d8551c158e0cb505268568410e17a7599fd87d0c2e867075223a8261c2b0e09db0eed82b1c398e5af90ece85cf4c8eb0b631cf8511d6df6a46352d7c87b6c13b614c6b83ac209c3c4e09db051d830ec556229c6b7dac76748c6a173d05b18576c189a1ddb0b6356ed62cce096704ed85f6c130e0bdb0513918d2fb6b34911afb576d6112250a4b6dac95d43e854db584788599c3cce15670eb38276c3bb6083b051d87bec130e1d47052385eec18b23f710bca85c442aa25d210e8451ad63ffe3d54bd5ac29ac2b695ab58489877ec2cce4bf8b95ac3004174a17a5043287ebc2f5e60b50f3a8548cf14a0a94b25ac8f5439a214d12c5ac300411e21d110b888e1042a8160b5860082e942f4a08650f3a82a54130e1d8704ed85f6cc58a16a70ba15acd63cea33fb0ba19e4d4aa6a166704b38276c2fb6098705ed918d2aa6b091305298558c8269793584138789c13b60a3b0e9d8261c187653a4a09acede42fc61fa705338276c10761edb05c3918d63cea2ab119f8568d67c422bb5157c8a282e46b1f2304028584ac46b1f050544508d61746292f0ef1570d62bc61f9d0ef1530d649f20b690b538b5446ec144358b1e82f92f06b27cb05f1560d6100209ed0f098c054f44a1deb05f5829cc2f6608730ef982cac12d614eb0ecd822ac3cb61eab04ba9a7543bc615e3190f96e143f3a1e530e9685874b88a6f0505a082304172a1d54b4eac200413da1e1304d18768cf5aa0b130b0e82f8c2a5a0bfd042e82d5416825c44bd6ac27b43c2609a30ed19cb56162617c30b0e58b56ac2a0c1b0b0d8246c2f660a730ab987fcc81a964d58bf28ffe289ab084b0fcd99512b1ab629519978586c12360a730ab9903562a1609733a4a57d5612260a5316fa8ffe2eeab166704b38276c2fb6160705138a5d2d6ab1ff32b228302ae6ab6ba51df854d56130e3df917a850d5618167494beaaca1bc9fca38551d249d3144a921deb05f585fac2f660873053985e2c3cb615f30ec5874ac3d560c0b232a85dc2ecab298104ca559563ffe15f90a6f5195613da332f328493294ea2a1de2b92ac30043a7609870a6885a5418a220d0b62ac79f42efa1d9cba2ac55942d2a09870ec38276c2fb609bb0b9d8d7dae0ab1e130f768eb842dd940558f5a8a71ca7e209db302453e562afa1e4305218590c18fa2ab4bdcacb0042cce096704ed85f6c3af60a27117b50e563fe60a0b0b05880342f661e730ab98306c2c96165b19979d852d32b09130ba987d4c11195195848982ccc1266094cbf4ac26ec3b7617bb04ed85f6c14760ca705138bfb2f52b09ed060c820642aba56d0b94ac7ea48a020818b14ad5854e6820c1b05f185ecc10967f14ba4ac5d349d0954958fb887e6c2cb617b30ab982ecc3c16160b05b8822c4ebb209f0bf8ac27b4183208190aae9ab84d7c957158651826a42bb947158fb88784c12b24de12a2c85f0cb4620b130ef185f4c3ba630e31857534562fb27ee0ba8ac2f64f22a161d0f1e8cd52f22b080104f68784c2bda17c3052e85574162632250ff48568c14021d68bb0adaf941031561584f68784ce6820be30ef18768c1346161d0be182c4c3cb6155b05ad85ecc14e615730ff9831ccdd0944158fb88d13c175a1ff3040585ecc10e61e0b0f85827c4bfcb0c3125825bf962cea1d76a7f2c306c2c36) (ReplayFast.packedGroup 6 0x1fa3047a87dd42c3a1729183a87a64419965838600823c413c215e10ef3878e4180a7a830b6687b34192e08971aa78b994941a1f1722e0853843ea17a838a708ed5ab5071d4d0ba69ebf2950708f1048987814120a1e170587878e4180a0801060087dc43c261fff0a708fe9ce7fa6e030b6687b342a5e092f1aa78b994689e7625250687fcc181617b305398782c2d161e5b0535856d42b5a1ced0f16824b4162609f106588e2fc58be25a50fea87a047f1a1d410b518218c2a821ecf0474924942ef16e038fb88784c3ffe42f904978b99497fa354f3b1292834689e1e2f0ff98302c6cee17b3053987d0c2e861e0b0b458796c14d616030f81856d42b5a1ced0f16824b4162609f106588e2fcff8a3f8d0ba78218c3b061ecf1a4a8767297fb573d0a975cff63a9a08cd29bc824ba87fb09130e6285b14572237b90f2d82d6c2f6615730ff982c2ce92a4cfd0ea682334f5fa1e17054982c3c2a5e092f0f1c85384180a4af91a135ebf6a5fa1de723fa85384180a3b56a97ed127412721f25060282a3c8f7a2664a67edbe34f3ea33650b92878e4191e0b0f0ef382a3c48226aa52fb6583f611e21fff0af4945f42a121e170f6b879dc2c5e08af0557826bc3b5e1db30f7c87df4100a17b52cbe935f4127279f4a6bec24e4cafa47250497595f6fd1a152f0b6693cf2b2fb1d4d0466824bc12727af8a8bec7ffce0fa0aa538069d1f411be1f97065b82dbc173e095f0a6f969f6ec02166704b38759c13b617db051d874ec17b617bb0fda9bea2e8fb1db305778597c12ae175f0edb82b7c9f2a54e4b83ec7ffccf7a090f05778597c12ae14df0baf876dc15be66e4b3dec2014877947bd8f3a9c1d467f66b352dda87d0c2e860a03297a50ef6180208f1048987ffcaa7a17cd04168265c2a6e1ef70b378567c173e0c5f0f7c87df4867a50bd050f87c8ce46a65b90fd38219c3fa21d3104ed8776c3db60ac704138731c2a82150d0ab285d943dde1d9d0b0a991d4163e174d0bb89ad543d6a0939323c542f6119a33653f4682c7c12726f3d8f3a93cf64fae2ab12b9ecfdc4ce7b098705c38276c10760827053398812e67b0ac72f3a87d8c73e1433d8ea69be342d9a1ecd058f9fa34143d553d8600823c43ffe503d0b20879042ba20bd10be887cdc196e09b70ec087be43efa4c3d3f52820dc66ca4a3d0b669fa34146d4a3dbf46824e43cea0a37145b8b4dcc40a26c11297530f63d9a1f23361c9c8d410ce1ddb0b3d8731c175217650b86540f63ffe444d3c4e97b7411be1f970ffb82dbc12be08cd0ba68787c3e3e59dd25eec2df4fdea082705138589c13b617db041d829ec2c0e1fa704b38281cf3bb1f2331ae5677648226aa53e7a87e9c13b6082715589fb763f6a3dbaaf6ec244cc5ba435d0b7e87bf4119a161f0fbe9c8d418ce17db0b5385ed4128562dd8600823c412261e9d04ce87b0c138615c30b2b8204c119a174d0fd38219c2a3e0c9f04ed8776c3efa1edb04dd82b1c398e735d0e98854c42a821d09050a82ec43c99735d8b8687d949d71635da1d68204a86bb1f7d2f2e8244c119a174d28ae85ebc3f5e09390f3a8f8843e8672b50569982d2a2bb415d3f2e9127282bb5ea5224e5f9768fea6cc4af2ec300418520a290f1482c743df208cd0ba6824e43eee14f70f3a8f8842e861f433ece873142d8a2b911d5c8796c12b6155b0ead85ecc10e60a730f3987fcc3a9615cb0b658586c41e6154b3e0e854e4e46a1fd126fa87e9c2ae22f39063b94e7613b617310a83823e2fb3b599d2ecec7c8ce46a08670eed8781c2e4e08b90b4285c0ab33b09ed04898240c3e4672350fd38219c13b61ddb0a838599c3c0e0a53045c858cc3a6617830e8285de410ee0c770fd48561475723ef32662874a42a5225cd0bee9e412893b1e753edc5e2763df251ed0e6285b145722336522c28eae46f721e5b04ad8556c3ab60b5b0bd9821cc14e61e730ab9827cc3fe61d4b0ef5891fc2b9616cb0b0d8552c1616177105b887af42a721fd10b98937d4f3da781d3e0e87ffce83a1f9705b78787c3e3e0bcf1b8b87c8ce46a20650fb187ad414ea1fa704339bfb43bdd7c1d8600830a43c526c390fbb5d0763cea5a2d3cfa91fd4fb71781d848987b0c13861dc3315c87f3c182608250fd388a143ef16fed84ed8776c158e092729f687674173a176510c6893dc12522324a9f6c27b43bba0c1512e6825343a52179d04d685e6429da0c11192f5e7b612261fff0f7e8257c3cea6cb8a8f6c244c3ffe764d21b682a742d3a16fd0f7e8257c123a1f7d0f3a8300412860ca7055385a9c134e09db0eed85f6c14761edb04dd87a1c3b0e0c67045d9c8d4afea23d515589d3d439a215953fb6c7f0439c95f6dbe7a87e9c13b61f870aa38209cc6da1d9d060a82a542aca17950ac193dd2c6db17653a7250db613da1fff25568237c3fee0b6f34d687af4fdea0b7d10798209c184e0a270b13829cc13b61ddb0bed820ec2a16098b0615878ac2fd6155b053d8581c110e1fa705fd876ec15f60967050388f543e32606d0f0f8dab454fe34ed1f7985874399e31f50fec8aefac0db08f10fff87c8c102643ad0f8f9b8b47de60c19040c8733c125217a90fec90fe47caa7ec50e6c50eb612261f630ab1874e414a61685308295d02cb5b1fff0f5a829d45cde1deeb4d6c7ed41802371735c69ca9440ca62050fd38276c3db62ab104ca85654142a0c150aa0823943b394aad8489912b43d3a099d0f618270c2a3a1f132dfa8204c3cea1f7d23ba512b618020913043a87df4d45a5a2d3edc830a4145216290f1487ddcd87209390f919c8d43fa21fa704338319c2ee209db0eed85f6c181615070b338781c2d4e0a73045c85d0c3c561d05041285a143f8a5ab50529821dc2c6615850bbc831dadc5b084b0b2585ecc3ce60bb30f058282ce9295a2db8dc85ebad45b17751e668dab45cca7e8d0fbe83004929a7db90614828a42c521e2905c082c7429ee093931a69cf3416ee09b50bf29d74410ee733905e18584c10ce0a670eed820ec3d0e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x54e4a6d9d16cc3a2e15d732d9c2014893945b384029c6caf36717373132566ce14ae1eb7217a526ce655e3870b8d9c300411e272a530699eccc39c209e10af08778417c21ce70b0b87a5c3b2e0a570f8b91b4cbe661eb5145b88cbc2fca08972f5287be42c5a2e6519b2873b4135a0cb50aa38751c13b61ddb06538799c68215f338f3a87be4ce6649b92e029f54ace6708972f529b0caf6676b33056891272d66773330f5b91272e6676333049b91272c6670c01047887be4893a15d10ee885f4429ce16d70b9b85f5ce2660a610f3a8ed5ae26742330f5a8a2dcbb727ea5041b85f945cca162d19b2873b4135a0a4d056385b1c946709db0eed8329c3cce2294a119d68d4fd4a08373619cb9942c5a51d2ba19da0ccb7a6175705c785c3c2d1e4832b419d6f4c176d48338e878263cdfa61cf9049c88194586e6204b7e9def4c97a54fd38eb582dac2f66087305f59d492f7a715e72de9c30143c726dd2a5e9deb4cfda643d32ee987d5a87a74dd33ee9c779cbba70c0536e9c79d4f5054dd3b7a99874c191e162d34e99274c3d6a7928b4e9c298445f149d393328b994a3a733650f765874e893a1f2523de5fb4e2bb21725051c878e4e54a150f3cc991b4e14c23f70bd69d134c2bb21725051c878e4e54a150f0fab8223c3bce7993063a829845ee2300138d25134e91a640d30fab9434c2fad48d38ef387c5ca1a70c053069c31d4735d40d38f3a989949c86088eb7a9c5ed49c854f538428824c42a81575385c282c4acea7082705138789c13b617db051d874ec3b760c3b329250d4ec1fa0a4ebea9d83f42fcd5d53844b9fbe2daa7155b30295354e3c727ef8baa9c5394aaa70b110f6a5954e13b617db0f6d826ec2e766524a4a9c5484146a1f8d061e8a85282a71d7b3a5285deabca72edf06005b94e2df27c530f6785dec692a49250bed8f6e42d4e244aa529d3b943b3972538f289ec92a4a708010bb89e09416e17c538b7c99e4ab8a70b0f0ef39ee4a98a773b922e087c5aa8a735f132405914e3a7608bb04ed828ec104e166704d38e442a0a709210ec85814e57227a24a029c276c104e79f8afc9c27a43b420cb4a7c9c7e9c13b60827117b59e4e53221ecea3c9c599ccb097b938fab9ec22b7271d7b0bbd87dec13b617db041d8209c2d4e0a6715f75b64e16261f053f825d64e18e63a6f32125964e16267f050b0e5e64e3f6a4292acc9c7ffc49721f8f0a7e8537aa3271ea90bb48550283271fff049c858e43b1d6e93ad4999a4c4dd5769385168731c161966938ebd87dec13b64512ad49c7b6c17b609db0bed87e9c12ce2596a149c7ffc8126090f05778597c12ae1f8f0a6f876bc2ebe1db7056f853f43c7254e4a849ce92454823d38a049c7ffc49726de3046f87e5c196e1ff7055782dbc173e095f0ec783014ca260aa53b008599c12ce09db0bed875ec17b60a271b755944e2c727912a289cfbc4c3e979138fff9844c3a9a6ea504668e45c3c3d6113bb09822cc398a16c50ae28f25c5f2d76138fff9e84c3e3e16cd3ff15e84e3ffe14e1153393e043a32151913758aa443c3e6ae30b7c99f8c179d74138eb290092a8270c010ebd8261c632e1d190a8c85654132a1e2705108218478217fe3b95285f94132a36611b485df8e3a32151933f1c26a4804947e38f6d826ece9ea56c5137552f8e130e1d8704ed85f6c3db609bb0b9d9d3d2dbc70c010ed990b8c18520a290f14879dc3dee0bf70b0782c742f6e1e3906028786416f6177b0eed85f6c3c0e17270b5387d0c914a4ae2b571cb994cc854ae3848985c0c2da608d3045c50b8e180270630eeb858bc2cde156f0a7785e043f02089d2c71c7c3c3c7248e3860285384f6c550e3848982a54130e1d8705c39bd8e13b617db041d8599c2d4e0a6714ab5ed8edee209870ac38761c170e178704ed8776c2fb6083b051d85aec3cf6150705d38599c15761e07064385a9c14ce08fb0ba18dd843a32091331318294c2c661d331f5c8284c3fc616cd059c85ce43ef23f7906385898e11e209130b8985a143a4665410b0985b343d9a16e30f3c855e4ae822df70f525c18e12267aa30b7e87bf413fa0b970f9b8563c12861e3906028329c154e16a704ed8776c2fb61edb0aa38791c2ef61d871b488dd843a325ea30af79928cf24a1d4d0b6687b34df1a171f0b0f8d53c5cca4a0caf51c30044ba264a3048a82d942a821da1055a5ea8e122644a30f618270c172617930b2b826dc2a3a1f130bc7878e4180a477532a05928e41ae0994a251c23c4b1861cf90b7c95f0c964662230f048779c3c725b2304ed8209c2cce341104d3828ec11766b22ad91c74ecd64714e139dc52c8e180208f10ae88774417a20a090fab8735c3c7241230ba185384562a1d1914e7826a49247082716fa8276c2c0e5740a091c244c194e0aa704ed8776c2a0e7222ab11c244c7cee560d065382a9c13b61ddb3911c599c3c0e4f24b111c24e4b8460b0f3c945708efdf26c2384788244c2c0a1e05048287b3c29c23fa71a4a8b63c69c21f4304ed8541c7b721d9d0a6e82b746ae977c3afd2827c2af87091304cb854dc19261e8f0ae7878e4180214e124928fe9c5322349516c782dec2ef608fb324085d0c3bb617db051d8781c2e4e173b0bc394b0c3b3a17030bb185cf429d21e9505b2873542a821f510e68856842c4a14f8a961c537439ba0add0f4a83004102a17350aa08d02429a20bc10e9287ae2b1874b4304cb854dc3d1e1e3906029bd0c119a336527a15bd0e8e4a0a1ea7a1cb9948e8616cd332182c7a8e8727d71b489990cae7a0b1ea5a1c300411e241430ae885f4414121df10fab878e4180a5943041b9fa9466ca6942aca1c7b346e8d694397329990c146e14e10b668ed5a828743fd254196a0ccb0656e4a721c301476ae27d71b485990e10021f7104f68784c3ffe354f3b1289c3c689e4a0d0ff98202c181617b30439829cc3c16168b0fb58306c3cb6151b0f15829ac2b6a15ad0e76878b4125a0b1304f8832c4717e2c5f0fe2896943faa17d50f408fe343b1a) (ReplayFast.packedGroup 6 0x1e5b15c89a96cbcb60bad04f8830c4195208d72a1587c2c1116087305398202c2ed6671b0eb85796e39da0beb0bf5821cc14e61f0b05a5823cc18165c5ab52dc5be439ae14e92091826a43b3a49230ba15716e10021f712c8d827c419621d710ba08258412420ca90ea4990ac11ae174504628bd8c2e321ffd0acc53e6e10021f710ff985c2c3ad61deb0bad9a66c39da1cc505e28ae44b236095b05ad821cc2ae61e8b0585827c419621d490490937aad337176d05d6876b4ce365a9b0b7c8735c82460ca904d485d0c11ae2df52a158594c5ffd5a9b840087dc413da591b2575875c413e22fff05908242c2a1616530439829cc195209a904758586c11ae2df51d7898cc42e867f05057a9048c2c3a178d06318735ace3708010a90859c43d1a1e81258dc23042fe9731b8fb882ecc18e617b3053985c2c3bd6150b0aad8ae4439da0bad04f89646ea856691b86548235a92371f710fab8ab1c3df2166105d987ecc18e617b30439829cc3fe6170b0eb5877ac2de61e8b0a858556c57221ced05d689dbcd83709f1260dddfac18620c550eb887a342fe9781b8f669650c3e4a53552378891c4132a14d1041385cd49a496feba3fa9914ce77177eb8fb88784c572263eb0e7682eb43b5a09f10589830c4c46963ebbbb587dc287d70873257587a2c124249f4a6f5c77ac39da16c50ae28dee44a924aeaacf5c20043c260bad0ed689dbc4ade0af30b7985ecc10e6170b0fd98256c3d020b130f8290212b5d71d7b1efc99b1295d708010fb987fcc8fe60960a175c7dc44a921ef905d987ecc18e617b30439829cc3fe61deb04758542c2ab62b910e76824b413e20cb10eb8853d43b19776b8496882d458bd676bb5b58745c2bae0a2f217a5adae86d60a570f5b87abc12726a04a1b5d8b2cc79608cd0b16824e42f6a73cb32229ad544a925c530602985ac146e152f39d5585ae11e2091321959c9ac8d5654ab2335878142a0a734aa335dceac29ae08d7127c8ac54e415726b840087dc4d85676253d12877ac17d655ab053985ecc10e614eb0f058792c3e160b4b0fad85c64a856420b04f887a04175a0cb1049082c8477fe1d8d0fa28bd8c3ae20af531985ceaef6121de73591874ec117609db051d8209c134e29ceaad5c20043ee21deb05f585ecc10e61e0b045587c2c3d560b952a15960ac13e21e8105d6832c41242642aa355c2004196615c515c88796c2f6616ab0eb5877ac193614ed23e58bffcfc961e80aa55c20043ee27a25180a829cc3bd60beb0bb585ecc10e61e0b0f258232c3d560a9b058c91f2c3d0209210a9087484a6561d710618930aaa6571ec50fa287562865708010f09856b4639e4fd32b429cf143bd60beb0bd9821cc3c960bab0fb585a6c3cb61f0b05a587aac15361f5b211591f2c3d020921059085484cbe60a351bc4990ac15066d92a115c20049056480b30155b0ae2b8a7d4aa615c27c4175a642aaa15c2844bf49642b8fb8827c42f0a3bfeac15c2004168268f2a415c5c64a416420b0f40580ae10021f710eec9424c16820a110f40827c42f0a23a4a3e5c200413da1e130fff82d04bbe573cb8ecb85cdc88f163cba7659d72c3b2e1737049c879d4f61175cbace5875342e9a3471064b996cab397644512a4824e43cea6ecb1dab87b34191e08372ea95bb2e180a5c52a765c785c3dae1f2f0a97824bc2e9a09390f3a87b34c88a22273d7c58b2e11e209130f3a9492c2c0a1e050482854143c2e1ed70f97854bc3c5e093925bc8293c2e9a4f4b049787b34100a7af8a7a5ddf14eb2625490587830147f4e6e533ea594d2ce69772530ba754d2e82a637610bd49e92afa9708010459832cc398a16c515c88796c12b617b30439877ac3d165e4b05b68bffca8027e4b86189d112bc9708010a76898c419621d490eb882484d1097a4bbd12829cc2d961dcb32459b08aa4977bf3049c9d12c119a7593322583014d095744b8ecb9e6cc13dd644b9563895243bce76e504475a12e180208f126299fbe42ba21dd105e885cdc2fae0a373be29d64c8b820bd524528f9dc6ec20ca70bd48276c29f6082732c58535c708a1e512c208589429a1658b84ac82264e31608d7122e8749496f1718b840087dc4891609210a909f22c19661cc50ae28ae443ae2095b05ad830c410e6157317ff87a2c161649f504f85f22ef44a0a730b658772cac461cd73245c56149109448b840087dc43d020b410ba09ac2c175a1dad13188ebc447fe0cb33b12877ac17d6670b8bd9821cc3c161f0b3be15ac2ee78a790b3d1294984bc160a730bd985b2c3b960af305c885e14910a56230e6b5e42e3ee215c515c8875c43cb60cb10bd9827c42e165fa4af05c7dc42dda526105f585ecc10e6168b0f8597e9413e20cb111a45c82e964a3844a905c2004124265f2a105c20043ee20b410ba087d04bf4a09f10658875c43d8a0ac504cc5a02e39ca1e94a405c20043ee209210ac887a0413e20b412fd25bfce100209210ec895fce3d020cb123f9c5d043ae17bf3849c98fcc3d9a49b30beb87c5cf61163f3841b8225cc4ca16eeaef9c5d0411820b550606829744ec165f38400827b416424952acf9c785c3dae0b0f0f178293c180a0c751fd39cc92bde708f10489832342d9a63b30502878142a0a0a170f0b82b5c3dae0a77051782cbc3e5e1eaf213982984ace60805247982c3c3c7217b535395a3ce11820954a479d9dcc149e0a390bda8fdc4130e0b8704ed820ec104e0a67196b59dce2f6a093913eb90be4125e1ef90b30879844a9208cd05d987ecc18e675930bd9821cc14e6170b0515877ac3d16150b0aad8ae44bce61e2f339e9c692bce7162d0e7689dfcbfca3300ab39c5764f4e67bb305875e9ce180a1e753539d6e4c4fae4f932a098f7e465ad4273b3d982c3c180a1e393239901ccf3260a4eb239d01cc149e1dd90ba7879d429c254132dc989f5c80a540738f3a85384a8265b9313eb8276c104e2bf4b3d9d2ecc2bb27bb385ec85d3c3cea7252a5d9d0d4c14720805379e58ecee866093926d987b9c3aae))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb1f208bcfdc42fca098704ed9ccf29c2f0c0535395d85e2d9a1ecd058f8287cd84e1e8f06028fe9cb7ce75933be29b05c964e64a70eb85b05e2b8a16f90ae78b63c532234950ba187d0c3af6177b047d8276c2fb60a3b0b9d85e1ce3ce1eef0b1690cace4d64c352a558233ab7cf6ae70b7c8573c5b1e29911a4a85d0c3e860b7b0bbd823ec3bb617db051d8781c2e7617870ac194b0c3b3971e786008580c3b3a17630f9e85cf43d2a0b650e6a8550468121cd10ad08589451696ae7b83387bbc41de1e4f33339d39c964e1d71307387db4a0cd74e78400830043fa217410f40878842a821ea905b282c44b04960e78400830043ee21e130fff87fcc10160c0b0bd9821cc14e61e0b0b458796c3e160a6b0bf5856d42b5a1ced049698fac3c5a09f10b48824843faa480b0589879243d026a4504678750410c615410ae7823a4148a5667a1228dd82cccf1f710fff82ecc3f660c730bd9821cc14e6086b0ef587a2c2a16155b0ada8ae442b5a1ced049698fac13e20cb10f249a76ae0cf162d2dd35419e3ee21cc515c885db43cb60b5b0bd9855cc3fe675db05858b44c3ae15ba7b6d3873142d8a0bc515c88dee43cb64b27325388b9adb4f08010fb88784cb24e4b273253875c43fe6080b060585ecc10e60a730f058796c3e160b6b0fad85fac39da0bad0ed69596413e20b130aa9950ac810a1e4f2153c7a0419520c8516c7878843a3224f918805929e10020c010ba087a043c422d8f0aa085d0c3e861ea90ac1885d43a322a750ece85dec11f617db051d85cec2f0e52c2a593c2004180216b10f5887a042b9e1d410aa0823a4102a0c511bb0832d464621d7aac93c7dc43c260bb3063985ecc14e61f730ff985c2c3ad61deb0bad8542c2ab61ced05d6876b4acb209f105898554c186240850eb885ac412c16c278fb887ffc3df2166112a482ecc3f660c733ac985ecc10e60a730ff985c2c10d61d6b0ef587a2c2a16155b15c895f6c2b6a162d0e7682eb4b3d66c1aa9e3c244c8d8e1ec304e185e4c2cae09b70a8e87c4c2f6a49c7040287f8ab38f1ef912a48d13a938f1fa704338319c13b61ddb0bed87b6c137617270b9d85a9cb7ea6d74a363d7bcc858e0ad10e7382b5c85e972c784f682e34b5b21d8ca163d331c39c214e7050b90bd2998f44c70f4b824dc165e42f4a263d231c140a16170b6b90bd2918f6f470f738755c14ee42f4a063c7dc413e20cb11dff5bd1ef1f647470ba68d1c4eff56747864c983f28e8f08f1048987ffccff677870b02824142a0a1e170f6b828bc3e5e1eaf0a9791614a90e09390f3a82c3c180a14e13d5d8b9946a9e344f3b1287fcc10160c0b0bd9821cc14e61e0b0b458796c16d61f5b05359911c2b6a162d25069abec149e565905e1832a46ae964478f09856b49e0a6afb0f17967ccc7d61e2d25bc92d0c3faa0b130462994ec7f197787acd985ed4b70e1d970b9b95b92b70f6e872b728575c146e45852a43824e43eae0c050a709561c2df24b22aac3c7ffc5cca354f1a279d89418160a73053582f54562a15b50e8c92834d2356e878e8b8325c8fea45852a438779c180a14e13591874ec2e7608bb2ac08276c2fb60a3b041385dec134e28e0aa43c7be46d5a2e651aa78d13cec4a1ff304058302c2f660873053985dcc15e61e0b0b4585e2c18361e5b056d873cc3e161d8b0fad829ac10021f7104f68784c3ffe72070ada856b439da63eb0f16824b42faa1fd50589827c4108a7c450fd1963942b2209910431858743eea1e810eb482ca4419a4cc504885c81e10021f7104f68784c2c5a09b525069abec175a1dad04f882c4c3e0a7f052042858743d0208a90b58879a413ca3f4d055082f642f2177fb864b854bc85e967fba5fd98fec3b2e17370f9790bd297f70a570f5b87abc85e963fb8600823c4f3f615d10be8828243be20837049c879d47e8d79fbaa7d9fbec2bd21e390f3a95b94fba61ecd044b5fbeeddf61de7217a5bbee127256fb0e8b90bd2adf71e752b728225c3d9a0805367d5abee8b0a1ced0ef585fac2f660a7305d98782c86a96cfb931785f9ce9f717d93c4e553ee3c2e092f049c9f9eaf1f708f1048982984ced61eb5209d85814120a1e170f6b828bc3e5e1eaf0a9785d3484f60b0f0f7c859843cc2254905d987ecc18e609390bd9821cc14e61ff30b85821ac3ad61deb0b7987a2c2a16155b15c89b9ec125e7e7b8f66820149df16e7bbd3d873b485d6162d31f585f54a4c17a7b8fff856b4175a1d6d13b7856d498363300a13dc20042bd20c050f1c8fe9cd4e61ecd04979eaecb57615ad05d6876b43ada67bb0bd987dcc3ad6453b0a90859c43d1a4b1b04b059eee3ee21e130f0582b2c13961e5b04f882c4c18621f05205d820043ffe1d7104058302c141608730539879cc3e160b6b0535853cc151215b505a08315412c217f50e9085a34d84646bb8a9c821e2f57716f9361156aee100270bb205d914ec2f661e5b39ed8ae4439da17eb0539823cc18161d710ba082584d8461d210ec29c7d2e1771e2d0b169fcec81771eb136115fcee10021e130fff914ec2f660bb30f0585a2c3ed61e5b058998fac12421e810ba0875c418160a730535856d42faa1f8d329dc218cd845453b860087fcc95d61d710f1087f442a821ea93492504ee180208f137f595b942ba21dd105e885f442bae17370f5b876043be20a371a3887ffc1272781b041b9fd6c2fae5aeb2ded87d5c558e0bb30fd9831cc2f6608730539821ac3bd61e8b0a858556c2b6a2b912bedc56b485d61ced0bea98faab7b70c051bb09876c3a3173db8fb88782c3cb609f115c8830c439da3af90eb85d76e10021deb2575873b41242230924fa5a76e10020bb30fd985ecc87d561db840087dc43ffe0bd5352d856d410d60c6b0535859ac2f6608730539879cc17661e0b0b458796c16d60c0b0ff58ae44d1b61ced049698fac13e209212bf95a36e3ee20bad0eb6827c4ce3640db8618875c2feb71f7104da858b4562a491b0af4830146ec21d1904949cc6c9f3617b30f0585a2c3c96) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc1b12a48ccbcc5295eaf9c2a99424602a1de30ef589e84f5a946af8f76877ac2fd617b305398306c18b6332f3ef250abe159609cb235d572be3bd617eb0bd9829cc183664af862d912be665e1de2bc57c73b43bd617b30fb5972443f1950af84f68586cff4a6828bf97d3f5c3cad5f2fb82a8778ade5f1ee3043a980bc825e7b2f0b739f53af65f7d4f06008250417920c290514858a43c5209e70aab82d5c2cee15770b7b877dc141e0b81058e990bc3c3209c90a7b938bc2f6d412f8489875ec2ef66f630fbd538be3df2522f23179dd5c3eed462fb91782984a5ae664f0fdb528be4a927494b917dbbd4e469522f8489858943a4a23d52160826ec13b60ca70fd38a55ac85f0c8d31a793f3c3eed582f848985a9c12ce1743199b87d0ac05f7d4f046685d343eee634f0a7b53f3e139208cd0fbe85b34f69e1e190bdb87be43cea60cf05308952417661fb30639859cceb2617b30439829cc3ce61d6b0ef587a2c2b96150b0aad87b2c2ad62b911ee89a33c16ee46cf0fd38a3acb99d46cf8fb88584c14260bc30b518bce44fde09f11c5f822c470dd5ccf86338299c2fb6083b0b9d85a9c170e1cd136fa87d0ad19f1f950bf28fdc4b67250e2b067c244ca5ae1fb706429b6d43a0615030bf28b0149b6a0a52bda7c75ec3ef609db041d8599c14ce3084b1a7c2b34ba9e7d4f84e493f5aba9f0c0105e4830a414521e290b738555c2cee15770b7b877dc141e0b1d04e487df47c426a4f049c878642f6e5a4f3327c7c8ce46a0c852f1c5693ee49e1fb6b527c75ec93ae1f7ab927d4b5c14c21e750fa19c8d4bb3a0a6710208c942e89f1fff27eb85e5c116e17f70eb782dbc87ee08053fc75413e2aca1db53a725013e2cda1d08bfc7d403c3ffe174d0f8f92a3c5562658f2f478553cec1e52d70ec79664cf3267cf50eec87e9c14ce1ccf04ed820ec104e5a56b2c7c58943a4a23d52160826ec3b7609db0bed87e9c144e7ef5371257a3ef51e7cf50fd38276c104e1f2337499aa3af51f1cfd0f919aa3e190a428ea547c30ecdd4a0a3b0f139fbd2851f0c0104789a03cfdea167d04138309c144e16273efb8276c3bb617db041d87c543a2a1d3b0b038221c298e1fa705b3878ec12f61f070edd8259c140e450f0f528204ccff273f91bdf82d1415d21d3104648fde418c21540a287c300411e209130f5285514128a0a530e848548c2e2239710ba893d4c5241760f85309a03c39fa7ef505be8209c144e16270f138276c2fb6083b051d874ec14f616070fd3876ec12ce0a07061d9ebdcf3b9680fb55299ee43f6a75a4a807c7ffc2bb21725061c858e48326154f33a3829842e9a1f1f25ee89044d54a7cf50fd38276c104e7edca1fbd4bdcb3ed7df784138289c3c4e09db0bed828ec3a761dbb061d9b3d2b3ef4af7125c873f4fdea082705138789c13b617db051d874ec3b760c3b040296bdcf5ef1fb5367a56bde3ffe74fb0aa752bde100a72f78fda8dc5aa5ef0a612abb92ddc91ee1fb50fff8f85c18e664450539877bcdaa64be3192887c7a91ef1fff125c9fbd44a92082705138789cc88a09db0bed828ec3bde0a750e9d876ec187674f4a5bbc7ad4c6ee58b73f7a58ddea7e25d770f92953d2baef241135529f81467da3dbaaabbc7ffc2bb21725225b82ecc3f660c730bd9821cc14e609f30ff98752c1456086b0e75877ac1336175b04f58542c2ab62b9120c9857a43df21e6132d6830e43fb2154f0e6790edc6e2e1f710fff9fbd416fa082705138589c13b617db041d829ec2c0e1fa704b38281c8d6a317104f8878c43e461d710409832c4875a1f1ea1dbd91143dda400d0fe282c1471e175b78fff8787c119a78b70aec992dc896e0bb30fd9831cceb2617b30439829cc2e160a2b0435877ac3d16150b0aad8ae4483261f710fff87be41872154f05ea856d42c5a542b0e7689dfc13e164b78fff9ff5a896f254920c95e2de100a6f36ac5bc209c144e1e2704ed85f6c14761d3b0edd830ecfc096f378fff978dcba6e1d8f125c87ed4a8264ec504ed87b6c1376230f27c085cec703e4656ae9bc7be4a86e1fff2c9b87ad4f26e77570f8f5e4dee54a2c30ac9bc7ffcef8a75932ce387c7ce54a17e50fda82652bc6f0a61331b9fbd43c4e0a3b1259598de3ffe5a370a708763ab46f1fff0f7c8cd94556254870f6d82f6c18762a610f8f5b0de3ec21dc90ae493992a86f7ef504138289c3c4e09db0bed828ec3a761dbb061d900de3f6a230ebfebd064cce8e0c390aa753f5e18021db333ab82694174a17a50a8b8275c3bae09770617858bc14de166f04b7855bc11de14ef0bc087e04113a62d7049c821d483ad49d784ed820ec2cce0a6737125075eddae1f0f047e9238addaf1f7d04029438c3d9a72d70ea685ebc3f5e75933be29671ae5af16cd287154b5e2fb26746b16bc7ad4b1ad42d7aa6b997043ace6121051d85eec47a954d7b5b085724dc4144d7a7e085894ea4158d78fbe9638c3df2093904029438c3a9a16cd0f6687ebc2f5e7757b6138cd94a90d675784899755c2dfa1efd0fc98214c172e1f370fbe95fd4e1ea1542aeabc23c412261f7d29e3857342f9a1fcd0416830b418a6169704cb878dc2a6e0af70e97831bc133e085f062f8302419266a56a32bc7464a3f21518ad2bc7decf3f16a57849c879d4b2ea0c01228b9c45c2eea080535129d45c163e54870f47853847f4e49970b7c8573c5322349516c7875ec16f6177b047d85d0c3e8609db0eed85f6c147614fb04fd8781c3d0e17270b9d85e1ce3ce52c30ece85c0c3b06173d06548321411321e953fb683162932f08010fb88784c3ffe2e651aa78d13cec4a1ff304058302c2f66087305398782c2d161f6b0f2d87c2c16d61f5b05359825c2b6a162d2506873b43c9e0bad0ed69596413e20b130aa990214854d60978fb88784c2b5a4f050e7687bbc125a1e2d31f5883bc964e09f1058985a442faa1f8d0ac88218c119e15cf052282da4accd75178b6689f5c55624116a28bc2984ec2e4e170f479445ce22f080537a15445ed84e) (ReplayFast.packedGroup 6 0xa881d680824bb91030c0104788244de2021605048285f9482fe17954580824bdb602298119f894fc48e1272890ac3853443bb60c510f288781c2a82174f144682f6576030bc32a2c76c06104e1e2704ed828ec18767254c580c58b4f8ca8e0112a48b99458ca1ced21ca826b417b2174f0f2887e0c790a3e84d680c58b4f8ca8e0112a48b194645a1ff3040585ecc10e61e6b060d82dac7ba2332f383f8778c17c61fc32e487c4068afe7928d880df7dc530256e4c880c26d4867e7d54d080c300418520a290b14878a416ae1e770f7b8583c13924ddec700c784c2a160b0b0539855cc97de6829285782d6c5b29fa01a8228294b74030c01047887ffc18820a4104f0857843bc20be10f0482424172e1f970b2b8560417e20c9723fa879d4f40209c90afc93ffc399a08970b16aa00468121d3b045d8276c147608270b338269c53023910d400c2984192a0b151732873b4135a0cb50aa38751c13b61ddb06538309c3cce3910a7ffdfdfc14c214e10ef3963c411a216250e9287c9487fe68ff3484881fa87ff08970bf29a3fc872a177105b887f442e626eff29aa9c94ce9ca08170bb295164178625b306538a79c5a656eff8f5e8a60418fa0895332f91354104e0c270bd98276c3bb60bb30a6382f1c12f60bfb0e838751ca60a36e13280832d4182e084d2bfc5a3fe17b217d9040b85f9ce4a6204514c05fdfe68121d3b059d85cec117609db0eed85f6c147608270f438761c134e29810aca87d0c67e21cdd0e725b5fe2a8e1d473abfc276c3bb615db392a515fecea62980bcbfd82d4458a1f42b4bfc7e0c68fd497f8e92832e2e2ff1d190a8c826a47309417f8fc38311c13b617db04c38289ceca9567f86008209c3c4e09db051d875ec1876151928c987462c4ff09f935df509fe180215190e8c9df8c11d21ea91400551fe3af6177b04ed85f6c3db609bb0b9d900dae0ff08232037541fe692a4b3f0ebd85dec13b617db0f6d8599c2d4e7b951a0851efe3bc67ad505f156efeb86a09ecb5dfd3cfc40c25f3eb9dfc27b43ad61deb0fcd9fafc39d95dbf8b0d8a404c57d4dbf8f2d82d6c2f6615730ef582c2c40c23014b4dfc27b43c2615e305f185f7413466592bf5fc578c17c617dd0b4694f942c3956bf8f0985fac2ab608db0e76876b416266331295fc32a43a9d62bf8fb88784c1836161b0bd9829cc3bd61f9b0aad873b4175a1dad04f882c4c3e0a1fc3301f8578a817f1607361f8781abe7f21ef199797aba9e7f150b0585829cc2ae6161b341492fbc16b67ad4a59fcdd84cfc61d18a99fc30042f820ba8a19fc784c2c5a443f10308782c2a160b0b0bd9829cc2ae61deb341492fbca15e0b5b047687f0c17a63290af1fc5a1411460cb8a71fc26ec806d763f8b169f792ac7f6c551375598fe495e7e9517e75e8fec4ca2c1d14c08209c3c4e09db051d874ec18767db4ae1fccb142fd56c3f84ed8776c3db609bb059d99492887f1f4d33d75e0fe15c6094cac1fcd6e46129683fa7eb85d7a907f0913051997b12a07f4fd704ab580fe3c5a7fdea01fd3f5c15bd7fdf8400827b42a561d6b0ef585d6cec4a1ced05a985a3417ea1ff50f608597410aa1e64a1efc243ce01a08050fbe9bcba9bbf55df043a9bb7aabbf1f330559873142d8a15c505e28243c6f721f7d38f787b343eee25492d025bb7edbde1e25059282294e01a2c0104fc8599c3cce09db0eed8581c17f61d073f2f9637cc1a27a050fca926c410ee545905e193dbab1bf09ed3daf85a8c2ef20c770ad182e8ce4be665f382f858742f864c3105f18bf944a917b5f8fb8972bce7de4bef05398542c19561fab0b758236c78de09b5220f87654ca3e1ced0ad687eb413e2709f0bd987e6c2bc60bc3045c5f97e2fb20bd90fdb821dca2220c432f705997e1836091b0bd9855cc12e62549123f5c97e665e09bd060d8286c123617b30439855cc3fe6179b04b989524b1aa0b710f31822c4a53d705fbecf9de7c13da7e9f12a48ccbcc9824c310b0e5de7e17660c733e3285ecc14e60a2b0e75877ac2a16155b1e37826d440bd7d9faacf85ecc17665c9112a4930c2ab3f1e130425877ac3f361ced05e982c4c2ab60a7306398952499497e9f8f098306c2c364fe50bd9829cc136a1ceb0ef58542c2ab677ef19465ca7e56221ceca94fc7dc4665e09bd050d8586c123608730539855cc2f36150b04b98798c13e225493aec5c27e100209ed05d982fcc1836254919978778c10b60a5b0b2d9525410e61e730ab98762c2c96160b0bb882dc43b621f210ff48cd542f861e5d11e85947e100209ed0f09875b412a61d530af187e6c10b60a5b0b2d85ecc10e61e730ab982ecc183615f30a8d8592c2c16254919978c97c2ee216c119da87b042eba1fe90b0e828f4127a1634a20fc784c162617ad0e769dfbc665e1de30fcd8596c2f66157305d98582cd7dd77ef860d8246c2f6615730ff9825ccd7df2549391052fbe2c3664aeb9f7c796c2ab617b3053987e6c2c3644aeb6f7c2f5498de1f953ae8821dc17b26eef0f7187df4a3de71ef84029bcbaa3df1ecd0b6687ddc29ee5eefb6139521adddf090f04fc926c4a8b20bc327b7953bc3c261df9063b895242b0a0bb33e328dee42f66155304cd87e6cb70954ef8f09877e418ee25490ac28568c18e637b905398554ce5e940ef84f68784c3b4609a3102953dbe3c2625490f3082ecc3f660c7304b99f1942f6608730539855cc13e61ff30ac58212c14561deb0fcd85d6c13d6179b0aad8246c665e1de30b5197ebcf5aa0c773d3782c4c3cc617c334a2831a4115217e8bd37c7dc43c260bd31fc5873b43a0a0c89045c878c42c0e539d0eb8531be16ee57513c378243c13f2606ebc37c7b8c3efa5db50fdb99d1c14c242d6b037dbd44121d406f853282fd2ff5f0bd92a2c57ebe13da47af0f0953ebe3ffe7f2f0bcb55ebe502a1eecb3d7c58b48d5d47af85d18568ce5a95baf8fb8946bc2f661ff32c6a859844a921fb30639859cc10e60a730f3987cac11d6150b0ab5827c412ea0cb13963546be1766))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x160b0bb882dc43fa217316408a104413b60ac70b3387934149a1e3304d68294c39da08a3192fa6f84725d84118fb88531c178e1d0d1b70828b41612729ee408cb004148616670f338276c3bb614c70ea387434d01a08b4fff0c778c17c616a305e1b1f84872a0bd94df087d3c58020a430f288799cfcea0ab4e3f0c5dc416e21fd10b988e1cc2e199be185ec85f643e9e164f0f2887e0c190a0ab50aa38751c13b61ddb0b038221c2b7608074ef0d0fe43d49ede18612877e4139e45012a4a82f8cfe2a0bd90fa7879443f060ab505a385d1c2fb60a3b0abd85fec3dd2697ec4f0f87842f5e14fd0f87827e55a01e1e18478873342d2a09870ac38761c13b61ddb0bed826ec398e173b11ea8534439a216513902874234dc3eae10f87827e55a0217af0e66acb84e9c9eae1ce7085ebc29c28ae18f4a8733565c309870ac38761c13b61ddb0bed8599c398e16a716009e5fb39c308f1048985dd429c21e9504c38561c3b0e178704ed8776c2fb60a3b04dd879ec2cce1e070ed385cec190e16a7047d88f54580214d10e6885d0c3e8624f90b2882e0c4fca1d090529826143d121ff97bb0cdd843d4a09e9053c832e3cec30c010f3ab8485eac20c29051482e04163a14f70bdb853f429c2091905bd823ec3bb60a3b0f4385e1c7ee21ccd0e7288fd3bac31ff9106b675863af60ca70e8c87d0c195274f8fab0c23c41226af21613087f34105a0c2d062f8302413260b1f0f478b1142fca09c90afc853852cc21ccd12e39ffa4a7e252f904c385e1c13b60a3b0b5d82b1c174e5e75047d829358b421d791bb06598618020a1f7450858b413b61edb0b5d8551c158e082705d3aea85594215410eceb728417f2087105718553384c39c610a7085e3c161e34913c94671861802091347d085e4c3e3a0c9f0bc798a049f0217e504e4857e429faafa11fb887a54399a151f7450858b413b61edb0f3d87e1c2a8e17955d508550414421d19048c8229417f224f904f46be86130e65530ec363e86180208f10489bc4043c0a15050bf8820242b26152f0587827242bf217e50a7ea2684399a53f1297c8971ce51209870ac385e1c13b61ddb051d85aec158e082705d3854ec11f6c5a10e8c884c4686216a5376291c238b431f25045282fe429a2174306288560c3e6a08713c1f626861802092f0b16ba28413b61edb0f3d877ec3f0e15470413994042f2aaca10eceaea842a8208e50ad4b72843d2a0bf90bc3827a4147608fb048c6ea8610021e210628832d4135a1ced0ef582fac5cca17b3043982ecc3cd60b6b0f408f74414624b1aee50c23942b5229850f4a6b28613da1ddd0ac1822d4135a1ced0ef582fac2f6608730f358306c16d63dd1383f85873d1430c010e9d875ec130e0ca70f4ab02843a320a2104eeb448381430c010f928229439a21f430fe087375a241af218600823c41412160904db876043be20a370fab85f9429fa14e1158a97dc57242a32104ed8261c194e1e950e6e827743e8608a50e8c68c861226156d04138599c5802229517a88b014154e1e9505298776c39ba16dd04ee85f1c2ece1d1905568249413a5b921e8908276c104e1667160088a545ea20aa7359c87a53a243168704c39a02bc2430c0104788244c2bd209f95080a8f042ba21dd105e885f441412160904db876043be20a3704e4ab404106e1ccd0bf2a908413b616070a6382f1d804236e11dfc905fc2eca0c7d14c085e54184e0a270eed85f6c3a8e16c70bd38259c3c9a0a4d2faa878ccbc7e1df905716908612260ac704138599c3c9a0a4d14c088a542d461e3304d682a9cb95e0a530eed873b411467692e010c29ec2c0e14c705e382c9c194e36e1044a85d958f8208a504928a79c3e860ba923c285ae38f83156d2f1f8b7d4420a1ead0ea182c947eea3b8d058687e6417867a010f289febc29ada3c18489a55043d8609c30ae18770c172617930a8e87c4c193e09c956808547c399a17e57f6087d843ac22ab10f6d8576c13b61ddb0b0387aec2d8e0c4d0f26859b4ade208710542854c43bf2230cff60c300411e2d0c17860831343c9a09ad0b36b330413b61edb04dd877ec3a126525058482a142a620b3b0eed8781c398e16b9118685c34161a0a210612877e4145a15410fe7873b42f421deb34bf85eccddb20acee660c30043a760a7b0b038261c164e0ca70a68873442d2a0c510f9a87f04e3e256f115b982ea4114a3e54f860c2b1ceafe16c6e860c30042c4a1d250f9288f54137615bb0edd82eec13b61ddb0bed820ec14f6160704c382fec3a8e16c705ed8291c461a08b90b4a879342f2a1fd106109f1842e621d710aa0832643fe60c510fd885e842f660ab50fe79a5fc3c9608cb0f8182b3c16320bd91f376d506144e22676d8065506180208f10489b7e042f9a1fcd0416830b418120993058f827242fcaa44156808287c399a964114c0831f4104e0c270f138276c3bb60a3b04c385b1c2f4e0c3b0b4a8b13441a1964186008fdc47d0a09870ac38761c119e09db0eed85f6c17b254590f6d8551c158e08272f3a8781c2e760bc3045a8e7c4149a1df914268560c12f215410ece876a411720ab90e9282f0439a1a44185308aac469221edb0aed8276c3bb614c70ea3822d43f0608cf05ec95164872a796505e185dc4143e1fd10e6682c33bf03858105308aac469221edb0aed830ec13b61ddb051d8581c130e0ca705fd8789d27021dc510308782c2a1617b305398212c3f36161b265264e06f25208f10489858143c0a09050a82854bd510274e5328085d942e9e1d9d05ec951642b060bc30ba1b1606114a350cc2c0c23c4122609c97440bc4042c0a1e050482854142a5e1ccd0bf2b22042d4a1f257d408971c7ee272530ba187d0c130e15870ba78560c13b61ddb05ec95164104e1e0705e189de43b39fa81860087af45302082706138789c13b61ddb051d8581c130e1e3b05fd830ec2d2a65010fb285d3c2a820bd92a2c831441786350d065c822e44a921fd1049482ecc2f661ff30425875c42fd2173113ff7a207e202) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe370f7b8c7ffd66e21797045baf6c470aa33e532229ad55b162301526df9b54cacaa1deb05f5829cc2f6608730a7587c6d3ae1b371d1b88738439cee371ded8aa5c346e3bbb10af4878e528e2d571062baa5c33ae30af30f05822ac17561cf30f5587d6db2e1d571f2b88539d52e1e571e2b88565d52e1c571fcb88545d52e1f971ccb885a5d52e1d971d338b51c332e34d53050baa5c670aa33e532229ad55b162301526df9b54c3bd60beb053985ecc10e614eb0f8d82bcc3c1608ab05d5873cc3d561f5b5338857e5a8e1a6718b16857e4625e95b14938856b4bbca1fc334df98cc42e8a1f052a559bfcc818d9271840087dc4172a726b2c1587a04164215210eb8830c413e2161105d68255439ea1d8cea38d60d4e9299471840087dc415a216d10f688274415ae09d70f1b82cdc2d6e0b010a7e857e55f620c370eb88302c14e617eb0bda9d4243dda36910b1697dc43fadafb18f09875c43fe60c0b31c285ecc14e6172b0fb58796c2fd657af39636eec7bb6283b169d8af6c415a20ad704eb878dc166e66e4e9d8c539c142e15170b4b8565ccdc983b1862b85add7b63627f6c58776c63eae158f0f4785e3c161e1f0f33727d6c7e20234912b72756c6886a09eccad8c58b4ec7e5c3f0f76716c69aa615e6c2d8c59dc195e4fd70ad7766c618021fff0620940fc3f2dc9b1a7eb82bbb13634d530b477c6c69fae0a5ed8d8d3f5c39bdd1b1a7eb82d7b23630ab36c58786c63cea81b10530bc403036352d7588082d3b7d637d4f6f58c7ffc11be1f9705b787c7c139216cd7d5882a94b4f996b18f7b82e7d4d634fd70b2f71ac69fae1e390fc77eac6eb6e17753a2776ac629c2aab17558f2ac4ec01aab1b97b9d6db9563166704b38759c13b617db051d874ec17b617bb201b60ac6399a33f0fe58c30043ffe09410614828a42c5209e70f3b82fdc3fee160f05c082c7429ee090f380685edc180a642eec58c7b8c299ae8b18fffae8052b2208df065b87fdc155e0b6f05cf8257c3e3e565572e885764154a0a250a9285c942c720c390fec9064c2a9e1ccf04e4ab404a8b21e1f488082f0c399a17e50fdaa37455ba20a730f798542c12961ccb0f15832ac135615eb0bf58556c11b60b954a9887af4665ee031060d829842f6644c4ca98c7dc413da1e130fff9997d946217b305d9912dc872a0b710bb89ea54c98a4715394a85cc484421fd1179f8312c75720b9d2d1896efc513e0a5d0be185a64179e1dd3043987c242d461d55126f888cc2be6325f0bd487504516a09db1699728c613da1e13048987ffc13e61ff304258266c3f3644c50ef1879842d465faf34a282f3c1626559f0f118574c145a1d2d05ce855743c6217e90eb885ea42e6228b50a7c8276c3a0e0b2705b38776c16061e6718dc780c63c2609950ac38776c2cf61e070e63b6f44176609730bd9855cc3f36091b19978778cd28a0b132acf8574c145a5df92d4476f463ee244b721ca82dc42ee244c50fe88bcfc2f661eb90fe28306c3e12332f3262827c4173a68b90ea082ea35ba30c73225b987831ba333e53a6299114665e44b73d4a797463f6ab1d0d2e8c30043db61d270aa0873a42d79d9d184c385e1c13b60a3b0f6d8209c11f6563ed8e8c272412261fff0bf2bbe443b1e8351053087d843ac22ab1361b87b6c2bb60bdb0fed830ed5a0209db0eed85f6c10760a3b0f0f874ec3f76160704438261c298e0b270ea385b1c114e1dbb06238259c140e1e270e6685e5556a2439505b885dc42e621fd14fa8899e414a616850451a8344152a17650ece82cf43c9a094d0506859b43e6a56f1046885c4416062d3304529811341a308950e9ea9d443b3a1df9046e88f133ea30913045a82ad4c9aa166d0aa88294cade216850656982134ea30913133c874f414a6084334ca85a1411469de0d5a8c23c43ffe0bd90bec8733c2a9e1e510468832d42e22404ec1a8c7ffdeca21f250452ab5455a021e1ed6a8c7335ef2209130fffad504dafea45104ed874ec130e0b2705b39c95429a2169505ed831443ca216510bb287d942fb61ccf2b7887674e3e20c4704b382f643a7a0b030bca95164c9aa0bc37d007d94612261fff56808787c399ab5417bc8a914413b6093b0e9d829ec2c0e09870b4a85d943eca1d9d0e9eb41442bb60bdb0eed85f6c3a8e1dbb06238259c47aa17950e689c7c4c9aa0a9105d48294c11463e54d228c7b6c13761f87201b85e542e7617db0ec385a542eca1f650ece874f54121d051860088c3c2a8215bb05dd831443bb6083b0ea38291c5df1ef918a70a9e44399a87917bc8d4fc4eb4a098704ed87b6c9c7da791c3c887fe5f7218791b4c09b153f7230c011533a0e443d2aa3910ece93e042a321d190e74828842a822945689068e4613ba4f810e8c60e46180209870ec385e1c13b617db051d87b6c1376173b047d88f544d2995918489824e5c6220a9d0b4e85bf43dfa09fd0afe87e4c10a61f37048e85c7c2bf2ff1104e4879d42fcaa2916f48873355f421694ef48c7d843ac214e115588563c3db615db04ed8776c3df60ca70ea382d0c116a0ab50592822942cda1e510aa895bc4299e1e590a9882f64a8b20bc3169968a47b9222ab1044a87b6c6ac23094ee48c73343ecac0910a7e8563c11e2a09104ed874ec14f61607065382d0c114a16a536bf8534439a271f1045a853243ca2533f1a6a92fd4299ebb011f2a6824650e60c00e048cc2546b720994ff88c587c13921e750bf2a2c455a02158f0a708300429fa3095745082a9c134e09db0eed828ec13761e87045d88f5439ca1fc10e6862c475a02158f0a70853f4b07e1e94f188c3005cec20ba50bd287e9410ca159d0eeb858bc2cde14ef0fc0822743f5e09c9728865446472a1e12f288c21d54dc21ebd44f08298429fa0c950f878da355a0217af76f0b58443b920b5111ea826ec2b7609db0eed8531c178e1d471b7082ad43fa21f830bb887d3c17b24394eb08c20041226ffe10fcd8216c18b60a5b0b2d85ecc10e60a730f39855cc17661e0b0af985fac2c96) (ReplayFast.packedGroup 6 0x1ebd795487e552362caa9f8e4a2aa64a9262d4f954c2ebd71921f4f646482f642c9e8e4912a495d83f9538ca905d79bd842d4a16250e9287c94c7818ca984788244c3f2a91b137b88261c3b0e09db0bed826ec2cce173b0b5388f54580214d10ba1893e42ca20b830fa78742414a60bd905848594c5ffe5baeef94c300411e2091349e4821d59a520ba50432853bc2f5e14fd37b88261c2b0e1d8704ed8776c2fb609bb0b338731c2e7616a711ea8b00439a214d10ba187d0c2ca20b830e848294c17121e89046987c339a53091344149f5055f424f81314087b0c138615c30ee1854743e3a1f130bf78547dcec20c8d0a7e902fdc2521ff94894c32a43a31e1298ffca78a42d4a23d50fa1826ec13b674f8cf14c30043a3237615b1485f055592a228db14f28a43d2a0995048688c34164a0a850fa192fd42e0616510b938a55429a1ca29906b87b6c13b61d3b3a7c853442e6a1d42d114c300411e2156d04c087d942f8208210e68874ec167609db0eed85aec3cf615070e6385f1c2e4e09e90f8685c0c3d5a1f430af88789418e21f78c414c300411e20c290514878a42c1e1f770a7e824643af60b7b0bbd823ec13b61ddb0bed828ec137616670f0385cec2d4e178711ea8b00439a214d10ba1859442e6a1d090f4a826543b121e890f0685ae327930c010b3abf72418520a2968647f7261802f9c96ae482e942f4a08650a7785ebc3f5e14fd457075727afe2151f064fabe8429fa1ccd1c387e726191ab4c90f4e8547c8c82afa12a6bb83253d91f1c985d9831cc12e617b30539855cc3f36155b048d91efb7d930b250452931833d930c010ab2853f43d2a08150aa082c45b99234bf0e9d82cec13b61ddb0b5d826ec18f61e4745648835b559324f90f12880d3159308f104528309417f217430538824d42e6a0b350f6a82b246289dcc98b5288f542e8609bb0b9a8276c3a761f50da64c3004fdf20ba50bd2853f43d2a6f610b529fc9371931f830f289135c5a6ac849107f723263a06089139409a88445e9d0c9f06487fe42c31e0c98478875ec2ef609db0bed826ec2e7623d536907bd26c5020b43059282295c691f7498ece8328dae9309a90ebe8d5d3ce930c010fff8250418520a290f1482d5c3dee0bf70ffb8583dd0920c7751a485864650a1778f1a4c5a9498c1a34986008250418520a290b14878a416aee84905fc831db9a9309ed0fff858747e4a0bbceaa4c796c16b617b30ab987fcc16167494fca4c73b43bd617b33a1087e147f19a94984f68784cb77e0823042e85e7413460bf50b46873b43bd60beb0bd9821cc3cb61f5b058985c1416a58e498fb8827b43c260bb30fd9831cc12e67c650bd9821cc14e615730515877ac13361f9b04f58556c1236332f3f8882f8c3bc6161d3d6a87a8c7c3e1e22ee24f6124104d9c4985d987ecc18e675930bd9821cc14e60a2b0e75877ac13d6150b0aad90edbf09317e50e6685a53b09309db0e668dfe3d0934ddf0bdb6a127d7120918e424d8484580188498b3a9cee4f40237cee824c209c144e09db0bed8329c12ce2c011f3b6fe279b120b0eefc4c57a53a119f898fcaa63c57ee1af89dfb882f5b9f131675331f87894164a08a50b528b0044daa09670eb385f6c1476db8985ed85eec6bedeb898ebd8d7e49149cb89840087dc43e021ef15fb885c5b27131fff0bfb8767c3cbeef710ef77f6263dce16170e8b87a5c3b2e91890f8b7362611e209134e84854242c0a1e050482829dc145e1f2f0f5785fc410120a930ac9bf3c43dc60ab368c485385c311d1898f17a4626299abf70f0c4dce943dc60bb57a4487b6c2bb60c3b04ed8776c14760cbb0b038261c138e15a70f5d8741c2f4e1e272ec0a2a25d5120b650ffca0c23d513156d138687a5395130abd119c62a262eea1565415887a542a5e0ae5040a9b54c18e20a7304b5825d5dfe21ecf05fc87de4117a1ce2fa44c53f43ff2ff0905b2ae224104e09db0ebd87aa43a31b889860089bac3d520b7b0eed8781c3c8e17c70ed387ce411720bc10e9889f94621a1dd4ff84c30057e139f090aa077c263a0630f4cf84f67454e1226eb106b8209c3d2a09db6b84c32ec2c0e15a7418469c263af60b7b0fbd8276c3bb6083b041382aec3c0e09270ed38771d06121e951e46858543b3a16032b8a60c263aca15650551b742616620cb8ce84c23c412267ef90be687f34105a0c2d057b831bc133e085f0604a9ac43dc60ab34ff88b115bfe20c750ffc85384180292096304b38242a8255536084c591c3c8e09db0eed8551c104e0b7b0ac38e5439c130c0104c0820543d2a158758048776c2c065120e304c30043aca0b650aa08205418a20cb50aa38751c13b61ddb0ebd8309c94a592098ab687b6c2bb60c3b04ed8776c14761d7b04c38591c138e1ebb0b638789c3a3215196404876749dca14e9065e82af410e21e9504ca855342aca09cce404c580c13ba16d4f804c560c1169b00986008261c2f0e09db051d87b6c104e08fb252985503bfe3b3710f7767fc63dc663a4f7f8db54c3d620a730a758ef83efe31cf976f86dfc676ca45f4ebf8d4094bdf21e250592822942d4a2c01136a8259c3ace17db051d82f6c2f767024f9f8d7cbc17c5b3f1c9f885e8c7ba193f184f68784cb77e0823042e8568c74820bf4eef8ddb949f2a7a3ef6f8c57e42df21ef96cd887ffd13e214df0ed78243c105e368d0baf82bbc3b6e165f056fb1ac4b32614e1283f627c63ffecef1046f832dc3fee0aaf05b782e7c12be0bcf0ec79064c497214e12a3f909fb9de30c01048993f5c18520a290f14879dc3dee0bf70b07831dc2f6e1e39047e878643af60b7b04ed8776c2a0e16670f03a0bc414a61e45250260bc62d0a4200fe78d3f5c3b5dbcf18a8b8275c12ee0c2f0477a46c399e30ad10a738755c2dae09370f5ba46c3c9e34fd70adb693c63ffe85b0e278d3f5c39dd84f18fff82f242fee4fd70f07663c63ffe0bc90f738755c14ee0977057b857dc2fee0c0f3372683c63c260be30ef187f0c99c9bf71f7b885b9c2aae)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeb19682487fe42ada15190e8c9c5fc967e09a90ece82af43e7a0cbd0f4a826559db293d9065385a9c134eedd904ed85f6c14761f5505638571c1176340904e6874d42a9993d98ea185d0c164a2c010b338276c2c0e15a713f2832e3dbb30ca7055385a9c3d4e09a704ed8776c2fb6083b051d85c1c2a8e0ac70b338781c3c8e1da70ae382a1c11762c0160ec857544fca0cb90e928734383b3156d04e685534a7025f55055a85a143aa21ea4e76cc53543a860aa70eed8781c2f8e310d1def832e38db308f10489b2b64185aeb195bf8b41243ff22d0ee56cc23c41226d7f10be687f34105acd59566c8591c3c8e09db0eed8209c16f6ecd98ffc958fb59b31ff9786c8276c3a761d7b04c38329c2a32ad5912ca85a943e8698d96c6cc835c3d2998d9860082d9439aa15410ed08d023e1b30c010ab682b1c104ee3590eb282d943b3ab0090aa0858549dca09950bbd87dec2fb6083b0b9d85a9c3b8e09cd55ac8735439a234090b52856842e860b3d0aa66ad6618021f430ea185a94167a14d10ad085533c6b30c010b6a87b542c060b110eceac0242a8216150f4a6b5663af6563ee6acc7b6c2bb60c3b04ed8776c14761d7b0b238751c3c4e1ff90e8cb202554b21d9cf4acc23c41226eb990be687f34105a0c2d04cb854dc18120a1f0ab2b296429fa14e1572c87fe52411ae59c72c8276dacb18e598ebd8261dbac21e94eb2cc551c104eaa590ece8580c2daa1e4760848776c114a0aa72a296a9663fcaf008e52cc7a3d90b2f45915588d2443db60c3b04ed828ed635209870b238531c3c4e0b1f054a85b54b5f23830fa2cc3005e0b2298104138789c13b60a3b04c38591c187616953aa985504142a8858e42cc733510b3b1a9058f7c1661802b1a9058f8c944399a09870ac38d9dca7e209db0eed87b6c158e08270f238731ceaa6150d0aa08285473e20a4d1c6b856842d4a14d0ddccde7e43ca23bed0f6d7ae674b32b39979cca2e663eaeddf0f9ccc53858631b3998600823c413c215e105f08779c112e15650a7eb96642c06090368248b7d43b3a1fe5055ab56662a8e4a330ea379666970209d4d2ccc300411e297190f5ea9a6413c215e105f08225c53020c7d27ca85594104e0c2704ed8776c3a7616470b638239c13aa1d03171f85f9c2ba61f510530832542e2ab1a97c4c8325b4d330c0104788244c53024f9504138309c144e1e27160e8276c3bb617db051d874ec298e16c704b3830ecfb6a15d10ee885f44106e1565618c832542e2a1d0d58d487cb4146e0a530f26878cc1499f8998fb8827b42fb2436130f090e54ccbe279316f9829cc2ee20b710b0e85c142a161e2b0b988d4743f8a267928ca8592c14921e7304f88296c11123af2cb8ccd9156352db197d8c820dcadc9fb19a827828dcadc9db19844b9bc94192deb198ebd8d7e4b5d5cb198fffb0c642dae1677061785cbc195e16af237270c6612261fff6d0c83274153a169d0b7e87bf42b2e1f370afb8257c1126683f0f71ae4643d6a16755fb8857bb723391190af7ba2c5efe270f5184a87af429faf1c945548563b2233a61905a182c94114a16a52eb07f8663c261de339f792fbc3f364ac1053985ecc2e8a1f85046d92104e13e0b12d30cc329c134e09db051d822ed1751da198600823c43ffe9ce90b20879042ba21dd105e885f4429ce1d57065b826dc3b021df1041b879d5dbd2dde965f4857e429fa1f570ab28a6049f2a157d063e8209c184e0a2704ed8776c2fb61d3b053d8581c298e0b670b638259defd21f250e688244d63520a370e669dd043a1a0a53056a8ee845569f7e98489ac6a4146e1ccd2f1f8743414a63ba1155a8740c15aa0ba90e68874943e71cbe99b22857e5a7d21ff951f474fa63eae325158d4828db47d315650f4abae25a0921fe5199c777a62faef7f156f47b7a69fae1db6d6f4f33c563521f570a7e8ac543ff21d190a8c85ea575d21cd70a74a47a42d4ad1e904ed8581c194e1f4314f3978fce9f1d1e984139df8b23d3f6e904ed8209c2cce1d9d10dc88a5415ba0aa72ac08776c39a2153b05487dba612761d3b06538734415221f990b548a79c2b6627dedd74c5e8c3d6209a9065490abc2f66099b0fcd96e143bc65bbf0b29b35245bea1ddd155a876747bf274f8ce74c7ffd89d216e70a8b85e5c18ae4faf0f71bd6c43d6a167565c4713a6180208f10fffa7ea411be17f70ffb82dbc3c3ee0690f71b41a5b2d2156525f1b15a43b1e6881362a87a542b2abd6966b487c94184a0bf923208d2fc102a1fe51fc8855043a760b3b048c82c4413b61ddb0b5d826ec18f61e7b0b1d8791c13d216210f28824c42c1a1d091f869d54b7ad31d7b0bbd8276c2fb6173b45d4735a69f0246411fc8874636ad347e304ed875ec3a32ca890a8c715a63ffe09f958d4be1243e3dd9698fff877bdefe291b1064693e05c2d2b1a90fff87fe43b1de1698fffac6a43b1e6981362aa0e443a3215191438b09a4ac7e09a90f54832a43db60bdb0fed8767413b617db041d87f9412761d3b0b03876ec140e1e9511ea874e4121a1e0d0e689b6c41971c2698a74823a558d21d9d0ee4857242b5256f0d634c23c443723cf70a7487b6c3fb61d9d04ed820ec3dba09dd0ad4824ec3a7614c704638734416ea0a9105c487a243e19d0698f5a829d52711e0698fffafea429bdc069860287b34b326dab0dfd4c7b35d56243f6cfd4eeea509e2f7a95bd4856759361f7a984ce900fb6f5346e5048787dddeb52700d0602823f5f7531ecd37976eea63dc6cba905e4825dc181e46e4e5d4c2f55a7518ba98f6d826ec6bedb3a984daafdc3a753df297b54bd6a410ea9da90fcabdfc59352178f7ad8676a79b52178f6ef88223b9b5309f962d4b26a3eb530c010614828a42c521e290b07ba1238b53a10158d4b77c42a3e0c9f2320873342fca7454e4d4f7aa42fdef1a9c8d8ac6a69e7ecaa919978306c123617b30ab987fcc12e64a2eef54fd6c418020c290514858a43c52e848fb54c30042f4a1fa50ace853bc113a1f0f04fc821d5f952) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x56590e7685fac14e60c5b05f18578c1346e5850589821742f3aa94911e8830343aaa0a310b087851617d6085b05f1a66142bc5fe45cddc87bbc2fae5444cf22c7ffc134a1d170aeb855dc145e0c6f0f37875bdcc8b09397ad8699163ffe8a4504d28745c2bae15770517831bc3cde66e50eb762917870ab244f922c7ffd8489b2458fffaae153f1241937622b09163c2e1ed70f3b858bc115ebf8905577b11618021fff5c22830a414521ef705fb87fdc16eedc85043a853f429c2a848dc22c7ffd008a1f97065b82dbc173e095f0ec7877bda0d214e134c0af5a48c82ecd8c022c244c10eaef856dc287e4def09ef85860082904172ec9b90f8b7de161226db85054e85bf43dfa1f37044987a4c2bdeef490ac776e179d0ac9b957428223b570b1fff0e708539c2dce0a170a8b85a5c2b2ec5b10bcb70e163ffed6390e708539c2dce0a170a8b85a5c2b2e179765c4ad616127216756ef8656161272c7b8f2c2c27b43bd617eb0bd9829cc18360c5b3c1a6661613da1e130bee8268d9a920b13042e85e743ee21e2d0e7682eb42d1a09f105fa88f442ed60a73046d6ba17ed0adf88e742c58bd2d0a0baefb42c23c4141217d74b42c2ed58f71e6859fc88b9434d0b1d7b0bbd8276c2fb6082723c976a1777321e510bbd937c429a1ca8584f682f0c1046161d0eeeb5d243b39e285ee428563c3e1e0b0f0fab87a3deb61dc8586008250418520a290b14878a413ce0b570f3b87bdc17eee848d242c244c3ffe1e9d04ce8230c3b260b930bc98315c2cae09b7060787dbc2abe1f130b498237c807e1ee36f82b58e42f1ddf058af4878e429fa1fff0a70a2415920a08230fe1903bc3ff2f3050fca831d57ad215190bd4a5be42f66086b0ef58f554ec49f3058bf7a7e242c5a1eb527c098a043a321519065485ea43a9e95050fe78a6443db609db7450a75842d4aca28ca82c7ac5ef7217b30ff985c2c3ad61deb0eb8950ac15ea1df53272724163ff2de04c482ec415d16217eed882c7e5418ea4be35eb4a98658409c1058bd187ac42bc670a10eb87781613daea050bf7a7e252362162d0f5a93e043a3256bf053985dac18b6e5390af185f759a92a949295f7a8163f2a0c7541c8af5a54c32c20505ea952442bc65e4134527081610020c0104f68784c193ec6f973fc82f54a92246410bf282f8c2bc61e950bee8319416cacd490aa0878843ff21519047485da43f9e0acf0ad1a3ce42b0a1e810ba0bdfe43a9e1dd957fc82c4c5342155b1d468f7435ff31e2d0b828f6841819f7f98e818e1d4112272815f6479fe6100209ed0f098208c3f861ff90a8c85ea52df217b30ff9821ac3bd61f9b40fc8242c2a161d0b0585821cc14e61e730ab985bcc2b9617ab0b6d85b2c2c360aab05ad854e47e6a1d950589a54442fba1fdd05eeac7e42f5a7c450b1a87e14108a5052d8fcc784ca4c2464104198a644846a1fcec0fcc7dc43ffe0bd50ada919043dda29910496857d43f9e09f10458875c32df35c917bdc979043f9dc6f98fff8b994645af9395abcb13e43f8682f9163287fcc181677c50bd9829cc18361e5b659c9ead305f31e130fff8782c161617b30ab987fcc10d60b5b0bb882c4c2bea1ced0f7685eb42b69c4f98400827b43c2615e30beeb352410baab790f058242c2a161d0b058585ecc10e60a730f39855cc3fe61d6b0bd585e6c12d60aab05ad85dc416e252531ee88765567e20a3105fa8798c3d0234b10ee985c842c6a5260d5bcc20043ee21fff163287fcc181677c526e285ecc14e614f10b45879ac3cb60a6b1c5f8f7442b6a25a5100f87a036af31f7104f68784c3ffe0bb30fd9831ccc84acc790bd9821cc14e615e30ff9821ac3e5617ab0bcd8542c195617dd0bb882dc4c4b215b50ecab352418628f3904f88798c3e620c490ee9b56c42c69e67984f68b9946a9ed5491a2787fcc2f661e0b0b4582b6dc4f215e30bee8268dfc72085d705c789e613da1e13041187f0c13c6cd49058982f75f6721dad0619731e617660c730bd9829cc3fe6150b0bb8989642bea1cecc23cc23c42aca1ccd361b8aac43db60bdb04ed85f6c3a7614c70edd854342e1a08ad0fe8874242ee2439505ec85f64159e1d4f05288224411a1f7b98f0982b2c13961e5b0a9c95d4c2f71c7b9cddc87b9c3aae0977057bb77c33773f3b904d28745c2bae0c6f6ef87cee61802c9b905d285e943f4a0b170eeb859bc113a0bd50afcbd6e414c214e10f8793454a401f5b9cadc9bdc45bf285b8cadcc7af429fa1f0f7cdcb2c630b737f2537b87e6e6a922b8c905f187d3c10460bd93ac8726e62bf2e9590bbaa74e414c2ab390600823c5cd7209e10af082f85dd72d6390ef37bae629fad0496acca5ae43b3a16030eb2b96632d731583365279ae6180208f104f6b77c42ba20bd1485c857a429faf9391916b4125097216a30beeb3524173a1d9d0ac187f9412261ff949ec8329c154e09db0eed8749c3c0e1da70b5e8286415721f390e6982a8b097315e32ddf82f0d9a921ddd0ffc876742c0609a90eb28577498020ab8c85cf58e43eade0b98f098d53daa92344f05898202c3c5a08730e7682dac2d1a0bf4c79cc2ecc18e616730bd9829cc3ce61d6b0aad855ad67e1fb398fb88784c717e08332406827c3567314e1609c72ce63f8608232e48827b43c261fc3041182c4c2c3a17ad0441890f439d9dd398ffc89bab3a73c9390a7e8a604104e09db0e9d9cee5ac721e8f45cc794e63bc60be30ed18208dfc71f93999168e8b43bc60be31fe687f0cc981c9398600823c5c27209e10af0824251091e139ec1ca04e58273d6390f47604e7a872b638ff1cc27b59a92161d060d8586c2f660a730fcd8556d41e1b639e51cb3e23ac737c65470089524645a2c650ff985ecc18361e5b1997a5444745a3fcce51cc300411e215d105e887d5cf8ca8e0112a498394645a2c650bec87fcc11ae17b315868321418360cb9199788bfba8731f2567c487d5cf8ca2549307285f6448ba08d6ec1cc300411e2c6d90ae88774417a217d10b04877c46c8a) (ReplayFast.packedGroup 6 0x1e5b04ad85ecc10e61d6b0ef587a2c3ffe16cd0f8fbda568b0a5e4b05b699c6c81b62ffed34ac7ffc3d6a176d0fb6b4a543ebe08df045b832dc155e1d6f05b782e7d7929d295fbd493f5d4d62ede97e78b2593052b1fff341f8257b792b1fff73228767c29be37b915c8beac43cb60b5b0bd9855cc3ee6170b058585b35312a1f1f225b9abeb312b1f710fff85b343e3e6afb36138f05ca0ce1d8f125c832c42d6299e504f882584810a1deecf8ac7ffd8e2a0a050b0b85b5c2cee0c2f0e9785cbc195e16af337271c563ee21e130fffa44542b9a1dcd05e682a5c3d2e1637049b873dc2dee0b2f0437829bc2d3e1e9f0ecf85e7c3f3e09c978d8873b43bd60beb0bf585ecc10e60a7305d98306c3b160c0b0525857e5136209ed12a492fbc665e50af0bb8878f4725a3354c88af0455c22b09c57bf8684563f2ac7b8e08ac272410021fff4d0a8320415020ad10e738555c15ae09d70f1b874dc166e08b7055b85addc9e21ee373f2ad6155f119a1584f68784c3ffea485780a83074143a1d13042b8295c3d6e0a0f0f57823bc10be1d5f0ef687fb43ebeb1b118da87e6c18b617b3053982ecc2fd698150f76858b417de0bb544b2660563d6a881505c789524439988158f1c9f503e02b08010fffa9f942d020bc9057387b9c3aae0a7704bb82bdc13ee15f70bfba13c43dc6e7e54fc4875dcdfca9584f3f2c7ad5cc89a7e58fffa1195b362f96575b2832dc3fee0aaf0eb782dbc173e1e5f04af8537c3f6a1fff7172a1d943ffe85e566f29d804eb6e16cd2f7787c7b9bcb166704b38759c13b617db051d874ec17b617bb3a7a617963ffe24b90ec78301533cb14e141c893b157ad279410e8c854653dca76010b338259c3ace09db0bed828ec3a76db88cf72c300411e2cd690f4a8759414421d9d0f9e873a4197aa5d10aa087f8c13b60bdb0e9d8221c2fb63a510edd8742447aa14d1046485ce43d49e2e584788244c3ffec76553b2892e43b1e0c050a70a0e449d8a4f810e8c85464ea82760177b2878742d5215a90f6e82b75cd0a1edb05ed8276c2fb6093b0e9d8221c3f4e0b670edd9d1443fc623d50548876241712483f18dc7bd9618021d9d0ff287cf4197a1e950510b448413b6a5d0d3b2d7bbd7d61c7658fffa1d96154a75b70b6687c7cbdde4192f5b2c3005aaca09410614828a416ae1e770abb87bdc3bee0bf705c082c74121e700d72b287df42f6af5650b92b5993eacbf5a90602a9993aacbfcf15358a9593cacb0bb55cb2695962f6ab964e2b2f1ac59b121f8efcb2c5b9c9f5db965fe32bc594d07e4fd776f4b259615dee644c4b2c24e5bbe1f16586008250418520a290b7382d5c2aee1df705fb82e04163a090f3806b5995ccca1e39047ebae243c31d6658fbea9995cccb09397ad4699963c721e190ebd82dec2ef608fb04ed8776c2fb60a3b04dd87a1c2e7616a70bc3873942e8623d50a7088fdbf8cb0c010b92a5194128216e705ab855dc3bee0bf7048783015eb519465b41f93f5ddbd20aef7ad8611963ffe1ee3683282bf43b2e17370efb87cbc12de099f33728797ba0cb1fff532287ad59f4a1ce10a7385b9c142e15170b4b8565dcc8a1796e7d2c23c412261fff4f22b58e54d4a15090b02824143c2e1ed70f3b858bc115e0aaf0bf882a4c161e1e390a7eba69429c2bda50ffcb67455b4a09db6ed26f697214a1e2eeed2fe6943d2ad5a50aca6b6963af615a70e8c826a43d5299a4ead2c55b43db620d70fbd820ec3b8e3b0cfcd2c300416cafea56b84666961546dea4f4d2c2f0c3ff2d1a504708da44528adea4e8d2c30046aead7490f54bba95bd4afea584ed87b6d7e11dea5865d8581dba11eea58f17a46c42c5a5dbf1c99b2a1413b625950b52a75834d4b0c01047887ffd564a0c290514858a43c5209e705ab87bdc17ee1ff705c085edc3c7214fd5a5282f0c3ff21e1905bd8776c15761e07055c822e413120b30da52c538412321d7b0bbd8276c2fb609bb0b3385cec2d4e23d516008534439a21f430bf0a029416ee90a5d9d4a46c42c5a5dbf51a2602963ee208f10489976d4b05e3a51048187edc3a120a53042482944119215d31d78821ddce921dd90ac287f141456670b0b156ac963ffea4250fcb832dc16de0b9f04af8763c8326b5250fca826d52362162d2edfa8d1429c258b727c0a1e45d249b5258fff877bd2c4a14e15eb49a204d8aaee2505e785e8de24ae9258411bf8e43bba1ff9199c7c497820a15e3061887e6c18b654910bd9829cc2b5a321f0bf5853d439d9ee2585fcaf5a4d1024be366b485464e8261e94cb12c7ffc3e3ec6f90530af5a4d1026c550ffc91f8dba72b5690a8c8746413b615db05ed87f6c13521ea90e9d8776c2fb6083b0ece8e9442d8e1dbb0463832f439d256f111ea875d4a38a14d0d212c244d904a0a9d0fc982e5c3e6e158f0f1c853f4d0d1c8258600823c413dabbc50520824243bce1e390a7ebbe143f2a09b548d8858b4bb7ea34553428208c29c26b230b0e874ec3bba1ff904ed87464104e2338dde2d064c180208f177628775c2cde17810fc087474113a1f0f674287e54136a91b10b16853f4bb7ea34505e185384dee21ff904c38561c3b0e178704ed8776c2fb60a3b04dd879ec2cce153b0f0385c9c2e760c870b53823ec47aa2c010e688ca0449f21f43054885c0c130a1e897bb07bb16180208f104f6bf9143f2a09b548d8858b4bb7ee28551a282f0c10461fc30b0e903bc3bba84c546628574417a216090ec0877c429fa14e10ffca9a143a3209a90ece8209c13b6160724bfbdba3198b08f104899fbe43f9a0c2d1622853843ff2d0c4c262c75ac16d617b304398782c2d161e5b056d82fac10b6e279729c743171e8a1f9b062d8596c645a17b30539855ccb24e1e0b0bf58582cd1b61cecc7a2c27b43c26e53905ee87f75ccf2592769a2a6d143b5a671b197382c4b368b78af7ca492c9c119e3fa72b3f85a95b509d3458618859c45ffe78aed1a2c27b43c2673bf0bd98782c11561e5b05cab851410e61cf30f5582dac3eb6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc390fec8553c399eadd105398542c3c560cab0fd585bac2fd6155b0ecab67d414c244b70b3082ecc3f6609734724a71242f6608730ab9b40343fe6084b04cd87e6c2fe6091b19979fc443bc60be30f1185874174609530b2985c143bba0c6905e7873b43f8a17e904d687eb4f74a092904f8875c416121fd11aa69dd542c0e0a5304ed826ec18f60ac726fc87423a01b09130fffabd54156616a3220f9947c2ca617050e76888643f5a0bcf7f0c8538c3d7a0a531e508c943cfeb1fff562aabd54156691754e74829843ac21f6115589b0dc3db609db0e9d87eed5bea17d905ec8553c399e0c8504488234414a236f52b786b7d63ffeaf550559a45d4872a17710fe8b67d42a9e0c850448893d4fde208d0ecfaebd5415660bd5268a6a7d75eaa1ee30559a87d3e3ebaf550f7182acd686ac1f550fac7e55d161c1f58489ab1555eaa1ee30559a45d53eea1e75507a824e561ea16fd0f7e827f42bfa1f370b8e8224c2c3e15ef5c8c8559414c22ab10eb087d843db615db04ed8776c2c8e0ca704bd82fec3a0e09d50b6a8c254168608910aa887c44145a1ebd0f1282294129e1ed92b7885f6461aa14cf042490e54e52afe1905b88773c2d464fc4d87aebd543dc60ab3508aad5d341ebac5548ba87b5c115e092f049cbbed33eeb08f148ba87824172e1f1723faa03536eeb1e770f7ba55d43fede775848987ffd58aaaf550559826743d8615c30ec982e4c2f26165704db8237c2a3e09394e748298429c2178f58d48327d5eaa1ee30559a45d43cea847951e085fbb6aeb91750beb99b932aeb0c0157aa830a4145216290f1482d5c17ee160f0a66824e522eae849562aabd541566f398c8bac7ffc134a159d0a8b82c5c13ae09770617858bc14de166f04b7855bc16de08ef0a77827241272ac5557aa87b8c1566e1150a66b3a143f2abf715e7887ad56352f3997142749d758aaaf550559853859631c275840087dc43ffe0ad10b6887b4439ce1557056b8275c3c6e0b37045b85adc9aa617577a1aabd5415661d710ff98302c2c1617b30539855cc18361e5b0bf58596c665ee7e579f8701d7ff6a1f2f33727fed7bf6a0a2f337277ed7df6a0b2f33727bed79f6a1eaf337273ed611e2091357aaba4d43f2a1565063abbcd5296a1d4d0e66b02d5a16a1e050482820242b260b0f0a97827242bf2f2450a7087fe59b6a08270f138276c14761d7b04c3830edb1b1cdb5d8da87ffc17aa15b50435829ac2f660a7305658272c18b6fab51bb087464f3f217a91e7b85d3cc9161eced8daebd543dc61edb0aed8276c3bb61d7b04c38329c3d76097b0e8385e9c6ec21e95040a87f9418e21d9d0e7187de42c0630c504f47ead75eaa1ee30559875ec16f608fb04ed8776c147616bb0a8382e9c124e17870f4a8fe44102a1fe506388767439c61f790b0187b3c2bba17a305e18578b296baf550f71b02d4e6aad0b50587853842b2a09870bc38276c14761edb0413823edba71d0b5d7aa87b8c156609c979dc702d75eaa14fd04e4853342bf20b0f406a7bcd611e2091357aa87b8c156609f904e4b77c42c0a09050a829ce956352152f0e66b2cd4530234916e2472cd75eaa230b729a8298455621edb061d8276c14761efb0b038261c3c4edf09054a8293c182a17d90ece8580c1946c5810fa1794d62b2a53f104c38276c3db65e530b528ed7cc9e9e9358bda82725e86adc3504788244d58aaaf550559a88d5b162e2850646853f5e73214e10b02824142fe2080905498564c3ff2ba350b528fe9d97aaca3504ed8cc6b746b2595651a8276c3af69129516a728d62ada1f870aa387f1c2f2a096d552cbdd23446bac5557aa82acc3c5ef3990447770d75eaa09f9661a878bdcc89cc35d7aa82acde351f4358a66abd53686b08f10489ab1542b9a17cd0fe6820b4185a0c530b4b8265c3c6e1537057b87bdc3a5e0c6f0b378267c2b3e085f062f87fc419260a1f04e4abd54299a15f9049cabd54156680d50f77b7fc5b1621eb558d4b8a14588a14e154ea87fe47f4ef3d565eac209c13b69d60f9eaccc6c13b61e7b0aa3aa9643b3a17655eea9e7e5e5a9bdd5860082dec2ef608fb0eed85f6c14761cc70b9d85a9c2f0e17430fa187a5429ba08150b9a87c342a820bc11a046a75618020b25045285a944b2ada854e6aa8b5413b61edb0f3d8551d54b21d9d0bb2bcb5416f6177b047d8776c2fb60a3b0a9d8731c2e7616a70bc38734429a21e95054885cd417821d430a6e87c33e5ab0c010e8c854647f223cf72fc968b561802093b0e9d875ec39a26ec50e8c6735709aa1edb0aed8276c3bb61d3b0ebd8751c29a21d19552c831446e0184d59a18875ec16f608fb04ed8776c147614fb0aa3827ec2f0e0899552c87675cd0a1e03052c6035758aaaf550f7182acc3f2a0c7574ac6bd563ffe09c95278b66c509e2f9654b5887ffd58aa81554aaa87d7c11be08b7065b87fdc155e1d6f05b78767c3cbe095f0f0f8537d6aaa1ecd7d5887cccec0209670bed82f6d58aa2ab1618c85d35bd61b555855287b35f5619555d62abdea5d2aa1e7705fb8243c3eee1ecd049c90f7bd2ab82957278bc6c5dbd2b1b17e78b13c5a3624fd70577824e5c36181558fffa7955f4aaede9065b679563ffeac550f3b82fdc3fee160f048787ddce01a17b7047e878e4180afba8fd2ac7ffd58aa82957e2a87d7c11be08b70557875bc16de1d9f0f2f8787c29be1d8f20c9b01a3f8ab4fd77bd4bf3c58d620aef29226b1562eea08cd060087ffd3e2a1f330459832cc15661cc50b6285714178a17c56cd8a13c5f2caa4f141ca825042aae0b570f3b855dc2dee1ef70efb82fdc3fee0a0f0b078243c6f722b910f2d8256c2f6608730ff9875ac3bd61e8b049cbd6a4abbea3950602823f42eda1f6d379785b3429ee6afb283387ac59de1a395aaefbda55f96183958fffa0a553b2ad1b10f2f676574d2a85957bd4b93c49faef1b176f4ac6c589e20aef62b29781466c985958fff87d7c11be08b7065b82abc3ade0b6f0ecf82e7c29be759315c89df15f562) (ReplayFast.packedGroup 3 0x868df3baa5c343ffef28d0fcb82abc173ea70d0af4ad233e51b09135a1ab0a3410a60b97049cb5c33851bfc8d0af4a9c33f91bec8d48ba8779c161eab0cf646c7ffda91a1f97055782e7d691b4193693a75236180208f157aa87b8c156691755a1a878e429faef0d04f0857843c120b97406abf6243d6a6b233d00874ec117609db051d8209c2cce09a71a087bc3758aa91756b8687b5c115ec075049775c37a4eaa70ccb86c7ffc13ceb774d386c7ffd22eacb0d0ec787a3c3bce0b0f0ac7aac363eae66e4e586c7ffd58aaaf550559ac6a5e3ea1f97065b82abc173e095f0f0f87c7c399aa9f50ef787dc411e209ed0f098244c3ffeac5557aa87b8c156691756834b9fd42bb20ca50512854942e4a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1fff56c6828142c2e16d70b3b874bc2e5e0caf0b57b1a335b1b1fff6ac687d7c3b3e1e5f7f4675637686ad98d057e8765c2e6e1df70f978557d8d19d98dd8c68230c14ae1eb7050787abc3abec68cd8c6ffa343d2e09370b7b82cbc3d3e1f9f63467fa375eaa09c90afc87ffd84ea868d0e708539c2dce0a170b4b8565c2f2e0c576346e45d4cdc9) (ReplayFast.packedGroup 1 0x2bd54299a1fff5dc682f243dce1d57053b82bdc2bee17f70607b1a33771b1fff49c68745c2bae15770517831bc3cde1d6f0fb7b1a33271b))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 12 ||| pos 26 ||| neg 32 ||| pos 36 ||| neg 48 ||| neg 72 ||| pos 76 ||| neg 90 ||| neg 96 ||| neg 100 ||| neg 103 ||| neg 113 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 12 ||| pos 26 ||| neg 32 ||| pos 36 ||| neg 48 ||| neg 72 ||| pos 76 ||| neg 90 ||| neg 96 ||| neg 100 ||| neg 103 ||| neg 113) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 12 ||| pos 26 ||| neg 32 ||| pos 36 ||| neg 48 ||| neg 72 ||| pos 76 ||| neg 90 ||| neg 96 ||| neg 100 ||| neg 103 ||| neg 113)) (b8 : f 8 = false) (b12 : f 12 = true) (b26 : f 26 = false) (b32 : f 32 = true) (b36 : f 36 = false) (b48 : f 48 = true) (b72 : f 72 = true) (b76 : f 76 = false) (b90 : f 90 = true) (b96 : f 96 = true) (b100 : f 100 = true) (b103 : f 103 = true) (b113 : f 113 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 25, 52, 65, 72, 97, 145, 152, 181, 193, 201, 207, 227] := by
    by_contra hno
    have : (pos 8 ||| neg 12 ||| pos 26 ||| neg 32 ||| pos 36 ||| neg 48 ||| neg 72 ||| pos 76 ||| neg 90 ||| neg 96 ||| neg 100 ||| neg 103 ||| neg 113).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 25 ||| 2 ^ 52 ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 97 ||| 2 ^ 145 ||| 2 ^ 152 ||| 2 ^ 181 ||| 2 ^ 193 ||| 2 ^ 201 ||| 2 ^ 207 ||| 2 ^ 227).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h52 : (2 ^ 52 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h181 : (2 ^ 181 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h201 : (2 ^ 201 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h227 : (2 ^ 227 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h25, h52, h65, h72, h97, h145, h152, h181, h193, h201, h207, h227]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 52/2=26 by decide, show 52%2=0 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 227/2=113 by decide, show 227%2=1 by decide] at ek; simp [b113] at ek

end Packed32Bank.L0Data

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
theorem Packed32Bank.L0Proof : Packed32Bank.R0.H1 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed32Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L0Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b26 : CertH5.Sinz.extAssign p w 26 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, true, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b113 : CertH5.Sinz.extAssign p w 113 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (113 : Nat) = CertH5.slot 48 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed32Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b26 b32 b36 b48 b72 b76 b90 b96 b100 b103 b113


namespace Packed32Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xd9e04ae802701c761ffc0ffd03fec37f817fa03fd0efe06fe817f70cfe04fe8147402383fda01fd87bf03bf40dfa04ec1afd057ef02b6017e869b439f83b5a0aad833f013f40c5a1c2c0fcd0c7ee08fc1f4d07268093011340f1b007e0fbe80e341b18331a0e8df06460c4687c341e180e1a1b0d82c300c343a1a0d0c050d0c86e090c010d0f06838300834381b06060206820340fe81efa1bf5e1df40df502fa867d027d435eb0e7a0c7a87dd40ef80eea1b75c16e806ea1d7506ba02ba865d609741b7d0e3a831d02df408ebf0c3a0fda83ed43768176a03b5876d016d4336a09b401b50f5ae0eb406b50d5a82ad00ad4396b025a0c5a802d4166806fa1d7de03341d35029a864d024d4026b0f1a011a870d41868086a0835c3fa81afa057d0dea05ea80f560dd405d50cea807507b540dabe1cd40cd5026a823507d541eab03aa0daa82d5406a83aaa197dc32a812aa01550f2a072a87156085400550fca83e501e54372bc07283b2a0d9502ca0cca826561e940e950d4a82a507254192b812506254112a1f140715018ac1228022a1e15070a030a86857f060a020a8205400283fca0fe581f906f9417ca1de40de502f2e19e409e50f7283b902b9405cb067202728639411c801ca1f65e0f6407650db282d900d941acb02b20f32839940cc834ca0a65c04c838ca0c6502320c328219600641fa507d2825f06e94174be1da40da502d283a906a94154b01520e52832940948314a08a5c01483e4a0f2503920592874960d2405250c92824907894344bc1448384a0c2502120412800961fc40fc503e282f101714038b805f03b140d8a1ac40ac50162c32883cfa01450f22072281917e1a4402450e22811102114008b07c203c2876141b080b0a1985c1308030a1e850742024286216088400850f8283c106c14160bc06083a0a0d0502820c828241601041e050702868102814040b8701030141ff207f81bf901fcc3bf01bf219f904fc073e82be7c05f039f20cf9027c0c7c803e61f780b790ebc835e015e432f3825e005e41cf206780a79033ec1f7007720db904dc0f5c82ae780ae072e4197204b808b9005cc3e700e721a7d053e0d9c80ce70e9c069c814e4127002721e39818e030e4087208380039013eff0fec0dec82f6407b00bb219d9807607b641db206d81ad90c6ce0b5803590eac83560156432b304ac00ac879641cb00cb21a59e0a581c590fcc83e6071f4373305cc01cc876641b300b321999c133003320e99014c024c86266089800990f8c83c601c643633e0b180d19063e8186028640433060c040c86fa408f830fa087dc1bd00bd219e904f40f7483ba61ae80ae90174801f01da436d3c16d006d21d6902b40134811a61868006903d480ea036a40b53866a07ef41f7a01a81ea90754c0f7831521b2901940e94828a7e0c280429041487f203f240f930de405e486ef43990177a03bdc0e9038920c4900240fc483e2607881b8901c48762066241313c03103d120e890d44054480a260c8804890c44802203c241613874201424121201081e090704c0c1034120a0901040e0483027c08101012000907f80ede81fc61bf00dbd05f880fc077c41be3817c067c413e201f01cf10678c09e011e200f10fb807b881dc780dc075c40ce20c7004710c38c00e03f620fb10dd805d8816c70cd804d8806c41d6005621cb1862c022c401621f300f3102defe19bc1b31059880cc074c41a6304de0298806f4126002621e31c1c600c621ebd075e0518808c61c300c310fe883f401f4437a3c17a007a21dd106e804e887b460ed006d10d6882b400b4439a381af06af401a2035005510ca8c12a002a21e510728032886947c1578057a1c5106280228821461f901b9105c880e4076441b2386640264403221e900e910d48c152005221c910648024886247802406c4416221d100d110288c3220122201110608020882047000807f081f8417c007c21ae187380338409c218e008e10070fc3ec01ec21cbd04b00f30869860a6002610e3083180118430c3801807e840f420ba003a10ed0c1b4033421ea10350055080a878728032843e420cbc0f210390c3640164203210e900290824870f10071081884097814420221870803084084208201fc103e0f86700270403820ec018bd0e60c318001821f4107a00da08750706a00ca082504117802821a41802f0290438820c4004410420f05c00f9e83cf40e781b02058186600260403021e8002810e40e0d0019010080838006804140301000e0083004080010020001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16e5873282ec4168912e5870587c0430b114e58bb28100231cb0401057383eac2ecb0f1b056d810ec3acb04090ab2c3d6416b20b41054283da22ccb0a0b058e8149415e60ef3029983c2c15ce0fab05d383d4a274b1db107ee476961cce14a505b34669614a60f0a88d2c7c042f811ea585758166c08111aa585008138422511ca58f8084ac2294b0fab02b583f1c087a0fdd078e82c743a4b0a09050582e6c15ce1a508f12c10f437a20fdc8d12c2bcc244b0bab07d58399a284b0ecf02e78145c1e2e0e77075b853e2278b0e6f02b782dbc0a2e0f17024b839dc0b9e05b7091081412298b0a0905058289c0a4e0fab02b58171c08b60ee70ca2c10f41fba0f1d058e86942348b0aed077f4491614120e09020e83c740a92048905a481622370b0b5d071544e161c120e0b07318122c092a053505b2816e40b1205d105824521635b2052e8c42c42643e01108587ca811541caa1b058cb885da415ce05e707d582bac1e361605872d85fe2340b05c707e383eac0ad60bab05cd82a6c2ff304010504810241fe20ab10758876e223f30acf02e78385c1e2e05af02b787d6229f30a0107058168415421a590282812542db204388abcc3c641f011979821d8129c32b20423026c469e609ba0fe30d04471e6177a0423051383eac094d1fb9824483c2c08ca041502aa476e61f020a710244466e6147a18d9026c47ae609ae0ed7028b8125c1cee05b70830462e61c2a0f15099c47ce60a8a0b4505928111226730589022282ec41c8919398200828f41d5218388b1cc28f41eb20e59027e83da2287305b10204460e608020a3d0554839641cbd1bd98245839f43bb3192902b74576608261a588cecc10e41c0911d987b783a5c0bad16d987318122a35b30e17053b44b660a2e0bf68e6cc385c0bed14d987d582e6a31b3195907e182ef23eb30e0b020583fcc1da614608eacc3f8c09151559821c8281232b30a3d026c83a0c1cb116598773865c234b30a010550816841e091459870b82b3a30b3048b05f182c4a3f330bab07c045e661f560f1b07f844e6617920415078545666087a19998dc8838ea23330e0b020583fcc2c220ad307e58173c09161099878b815ba3e331fe902d783ebc08de0e17078b8125c159e0f2f079b817643ea20f43073e82c0c0a9a04928ff4c3f4c081517e982d7811bc1c2e0497050b82b3c1e6e15f08f74c2d8c160605d88d74c14dc0b5e116902ec87d441fe60ac3094045da617560e6b07d5815ac1df60ee70d94445a61c5e052f02d78144c081605d305b1451a60aaa186987d583bea20d30e1702d785a422f53040b07f986c440ba60a6f073e8385c158605370fa846aa61e16105102e3472a608760e3b07d5815ac15ce0bfb0d94c65c40aa91329876f83ffc1e460f7e8c94c3c5c0b9d112987b0811023c530b3b075d86d223453040102b082d841f011429870c83b9415891029873183d941cf117c987ee82974219113c9870582b3c0b9e1ee1070b83c5c0b5e056f07f98102c176616a08c64c3f0c209110c9821e878c41fb91749828b82f5a36930bd9027c44d260a5e0f2f070b83c5c14de0faf0d88459261eae05d7070b83a5c0b5e0f6f09c84412617860bbc8fc4c2824141605a505d287b423b130be507f287742331305a502aa446260866051705778152a3513056905de44a261d3a054a8e44c15ac15351489850c8396231130411051e8282c0b4a0f1d02aa83f941e160ea3022582ae40bfa0b528d04c2ecc1c55120985048282c15920e5d07f883c2c2fe31051078d46fc6141210f10505477c60a2e0fb68af8c7d442ce205d888f8c2a8c08a6044a8b78c15cc15c60e2a8978c3e9408951cf18200828f41e6a04cc8878c38740a3a1ed08bb8c3dc41f011b718249850841e251d7182548124414611971850582cac1e560f0a8b38c280415d204e90e38c39f40b3204408c38c28f414160f3d025e83c2a37630a17070b8165a3b630a09020483fc408921eb18564812222d630489024e83c2a2563054d0be0472c6142e0b17054b8385c1e2e0e970297815bc1f9e17c08a98c148c14460e7c8898c3f3c1cf91e31822e877422c6305cb02aa468c6152e1881050b82c5c1c2e0f1702d7815bc36211bd187ce82e743ba30a09050583c74163a1ed1824483c2c1cb60aeb02f3473461c2205888a68c2e240b1118d182c58434609960f0a8fa8c16141db11751829783cbc1c2e0f170567829bc1f5e18108f28c14741c3a1a518244839741e151c518504838a40a5204888828c3eac15cd1f9187b583d9a2f230a6b052346e460ad60fc689c8c72441c151d918514815b416aa0e2d02a547a461eba0a288b48c102c1fe605d30c304724608160ff305d9811cc091604d3073e46c461c16040b07f982b4c0ba614a102454784620220e0a8b08c102c1fe605d30cd0470460aaa0be50244460463f420e0a8808c14bc1e5e0e17078b829bc1f5e15e1820583fcc15a614608f70c382c159e05cf070b83c5c0a5e05af02b78144c08160ff3056986e823ac305af0205455861c16052f07978385c1e2e0acf053783ebc2341146185d98122a30c30473073e44186087205048fd0c3fcc27421ba187e58122a2743040b07f98134c33430b43073e4468608161aa10b50c292c09151aa1820583fcc1c0614a182d9839f231430f57056b8385c1e2e052f02e784f040925152185058391c15ce0ead0b10c2e741e151a2182b28122a244304390231839f228430e0b07d18298c2d011fc185ab810c22f830493078984f061dc60e0b073e82e8c23830be3024547b0617c60a63024546b061dca0e1905fc4730614021441078b82c5c0b9e1641055783a5c16ae04310518815443c83051102204590609260f1302318178c1cf9144187048395c15ae0431051883d441e2205888ec0c382c09260f1302318398c2d030e7d05718122a25030a01027482ba438011881874b83f3a2103056b022d47c061c160aab07558122a26030e09070582d941eca0b5502c48122c1ea20fe30782470061cfa044107e783a5c152d) (ReplayFast.packedGroup 6 0xae705bd82fec1f8e0f67057983bcc14a61e4a88f5c1004147a10ab0825812f42be604d907ac83e0c1532058305798399c0ace0b6707d5829ac0ad60bab05cd8161c15ce0a4707e383e04168204c10f5582f74179a0a2d02668294c2cc51eab8504814741c3a1ffd0244861c4082a13628855c1004147a0ebf024082cf43856056707b3829ac1ed60edb029d83da409b11c2b850582bcc1de60a530a6583da409b2043b051d838ec1f560a6b02b582b9c16f60bfb07e38792a29970a0b056d83b6c0bb60fab0535815ac15ce05fb05e383dec3c970f0b05658132c0aaa0bdd028e8119230971b8b02004412e147a158b029e8664a37170fcd02e683d041ed1158b8e298662e14120a3d050583bcc22160e53052981474177a0a27029383eac0ad6057b077d8116c1dce1fb88885c28f414160af307798394c14a60bbd05138149c1f56056b02e383b9c21a20bdc8af9c14ec31e60f6b052983d9c1de51af3851e83d6429660f830d12463ce1416043b029d83eac1ed60ae707b383c2c0a660af288b9c2c441ca204408b39c3dbc36e11a73870b829bc25611c73829a8385c081d1873825b829dc33b11fb3851e810ec0a760fab07b58289c1ece1c0305de47ace1ca6056907798760c09b11cb385d283c2a29671f530200462ce08020a3d078d810ec29ca1b9307f88102409b20bbd025082d0434670f2707c082bac09d51433851e86e4c1f560bab05cd85fe41d36059b07b582bac0a7604e7092945b4e0876053b07d583dac17560b9b0869c3a6c2ff11f53826c83d641cd20a9907c04754e097a19928aa9c3eac0ad60a27071d82d9c177a12538ac983d6238a70e67027383eac15d60bab05cd86d8a37270a3d0733853942b270f8305794664e147a151307d583c6c1cce1c0305de8149c1e4e056b057584c4a2e270a3d07ff871e22627045b027585fe22a270a3d05d582e6c144e17f905de8166c38060aeb02734604e098e0ac707d5829ac1e36046b07cd85fe22bc70a3d0f3183eac17560b9b051385fe4177a0e9b0e818656221c70f81091283bca2ec70ab1020446d8e0b3617f889b1c282c15ce041705e583c2a22c70fe507854798e1ffe19788b31c2e7430e11a63820982c1224c70a01029782cbc1c2e0517050b83edc24fa044089d1c39e4147215a3856883f4233470af708d1c736417891ea3878d83a6c1f560f6b0513814ec337118a388408149a21470e0b05f183b8c37b11b2387718104c35851d23850082a44169a0493059783cbc155e0517078b83a5c1f6e0b9705ab85f741fa20a3105f482a8415c119c3873c8480c09251ec3851384af40a4d1ac3851c839f41fd204788a61c38241c160a9105a68124c0a5e0b2f070b8145c1eae0b8f0eae82fb41fda0e0c8921c28041c1204d1021483f4408620a8d028882e8430b91d838fc8814ea2b070fd10cc1c2abc1d2e0b568f41c28e41f7116838500838241e22051102c48110409a20e75074645c0e140204b5075a828323a070f6b029d4540e08f20405029a4440e147a0a0b02c98133234070eed09e44480e3be20b2e8e01c28f414160a930749813ca3ffb051d070e8749237fb052f059783cbc1c2e0517078b82ddc1dee0faf0722817cc14e604448c7ec39f421fb0acf02e78385c1e2e052f02b787c041625197d8f8083f1425b20e6e8b3ec17dc164a0fc4893ec2fa41d2205788a3ec385c15ee0b44883ec14bc165e0e17028b82ddc159e0ef7073e83fa414661f388b5ec2eac1cd612bd87d5815ac08b618dc8c5ec38d43aba0f57056b8385c1e2e052f02e7868f4169a0563020982c4a347b09ff055f837fc1cfa054d02098118c162517dd85488158c0af113dd85008115c0a5e0431078982c4c30ba0ffd02d0839f4278a14248c6ec3c6c0b8e1f5d89d2810f22ebb04b7053b84d7608720b048eaec38241e5204a902c4445761eae0ed7070b8125c176e05b7051c839e230bb0a01022086ec415c1179d826881622373b045702ab8385c092e0a6f0287844d23d3b0f4907f845a760aaa0f89020444a7617820fb88e4ec128c1cfa145905174427609620b7107c045c761f561b1d878d81022263b054d05688104c162614850782478761c120e0b056783b3c0b9e0e17028b83c5c081e0e77075b814d4260204390502838141ea20fe302c48139409151ced8500838241d820f110570816240b420f150980814d22adb0a39053c465b614020e09070583f4c17e60bb307398122c088a05650722814d4148a0fb105d88106415c20589073183a8415420ba1021487642295b0589024582ecc09ba0e2a8b96c38241fa20f5102c482d940a6a0ff907dc478b61ee604ab0292869141ffe0b29029f82c7c14fe0f9f076f83dfc16fe0aff059f839fc08020a09051e87c342baa0e6702b382d9c1ece04e707d5829ac0ad60f6b057582eac17360a2705738105c1db60fc7029d8166c08120ff108ba83e0c0b060a9907c082d04096219b9024482e5415920bdd05e582c7430e11f0d820082824147a0fff05df879d41cce056705b383d9c09ce0fab0535815ac1ed60aeb05d582e6c1c0e0487076d83a1c1f8e053b02cd82dd408120ff108ba8160c1532044307c0812c409120ac907a482c3432eb0a4d07ee445d62aca04008f3ac28f414160af3077983e0c156605330c72828fc30e2058b08ea878d416b20f59053481214150a043f05ef838540ac60a650548815e4176e0fb7070b8145c14de0a0f089ac7c040a691e3587ff838ec0ad60e87028682932286b0a0102cb82edc15c20bc102bc46f561c2e045689eac145c14ad1dd5857883fc22bab16650caa8475608020a3d076f82ca40a4a043d057982f1c1f8e0f830535815ac1db60a9b071d8759232ab0a3d050583e341dbe0b7f059f83efc16520525057983bcc1c660f83025982acc0a660f93023f828fc31ca0f0b054586c541c2e0a2f02518280c1ffa1a148d8ac382c14de0eef0f808122c17c60b5d058a838aa342b0e09057b814bc25ca0e6f07b78145c1d2e043702eb85b940b120ef1028a813443d21)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39c09f50c100415f205f902508294275430ff102048128416820f809e50c158c29861d229a50c6324147924a1877687844279216910d39816ba7e430b4102d84bc86147a0569026c82df416712b2195e08cc8608ae0b57070b83a5c159e0a6f055786dc25243051905284c4860a320f809090c282417560e6b07d5815ac1e36045b1c104c8860802040907f883ac42ee134218500880841c113821820483fc40ae219769010c75741462043105a88134439a2044095e0c28041c121d5d0eb8828c40862117302c44e706142e0b17070b83c5c0a5e056f0db84db0678821f509360c2b3c1c2e2ac182978cb061e26324102494f3061e261ec102494d3061c160acf02e78385c1e2e052f02d7815bc1e260493020583fcc14961ba091a0c3c4c7482049296a0c39c409113541942083c4c6282119894a0c2c0c0831314182d78385c159e0a6f0be04d9060ae20ff09320c3e7417593a4187318118c21453241853183e8c21453c4182ec828041dd205e90e384e1061c320af89420c558426921751087e4fe06147a0e19072c83e1409fa0ec5024182ef247030a0b02fd8159c35ee055492c0c28f415ce0ee707d5815ac087605270b7f83d6409b2041f058c86a2245030569026c4f2062dfe1fff02b582bec17f60ee708a34c20608020a0907338139c1f560aeb05d582e6c0b360489020483fc46a0304b10bb849406147a0a0b021d814ec1f560f6b051382b9c1ece0f0b077982bcc08a604b305de4b00614160f0b057383eac174e0e6707a983bca3fff04d902b481004147a04d907ac839a4163205190cbf45bfe1cd60e3b02938136429ff05690c6f463fe08020a3d026c83d641cd20569024c83c6432ff1a3305de445fe14120f090284876fc174a055502fd82fec14d6056b050d82a6c1c761cde8edfc52fc0aaa05fb05fd829ac0ad60fa7071d82d9c267d14bf8752864fc1f56043b05d38399c267f04d90779815a41ea5193f850582eac1eb60b3b075d8289c15ce1d25078582f741fba0f8d0faf8159c1ece04e7053583dac15d60a1b029d8166c39bf04d90734850e231bf0a3d0a5982ef23ebf0401051e8282c15e60ef3071983d2c1e66053307c987abc1432199f024082cf41ea60fa70233829ac15d6049b070d850e2333f04010500828f4177a057d02b483bf415fa04d9051d829ac1dd60abb07a382a7415ea0bf5079c83f641ef2051905e483e0408e20a41056083cc4097e1eef05d4811a40abe054505928668a3ddf0e7f0fb7843bc14020e09059884dbc173d10ef85bf855ba3edf0e0b05c9838fc26df0b2508d1869ba2adf0f1f0a378385c34de166f8592828fa34df0e37057b810641689146f85008285c1e1e044f05678110409ea0e7d05a8839d41dc60e8c8f57c28241eb20a3b029d829ac1ed60abb07a383e9c1d360a9d07a982fd40bea0569079c83f643d3a0bf88d17c1004147a0a0b07ff84a1c3d6619870dc782aa40b520bef0780864e408760a3b071d814ec1f560a6b02b583dac15ce05eb055d82a9c17f60fc707b382bcc1de60a53078582b2c0996055505ee81694143a05a3050883ce2371f04010504828f4261e0b81071886c741f560a2705de857cc1eb20f830ff382bca3e1f0a3d02e38554c1f8d130f8200828f414161ca7059a83cd41c3e0e81055e85f9c14a613570c5b845dc25ee0bdd02e383f1c1f56056b057382d9c1e161af7856582bca25ef0a0905058172c1e160ae702f383eac15d60447072d82f3432ef0ab10244445de141619b705ee87edc15e604cb078587e2428d20ae68fdbc399c16ce0fab02b58749417f619888cdbc28240b8e042707d582bac17360ffb0a5bc6624091118b785048282c0a1218d70e6b83eac17b60ebb0573874941e160bdd07e38109c0ad60aeb054d838ec16ce0ffb026c83d6415e6055507a583ccc0a720ff1074c84b5e1e9205f88e6bc171c24120bdc8c6bc2824141605c9020a86aa417b91357850581474143a0ecd0d2b83c2c2e3a0ae68d2bc282414161fe705798132c15960f4b07998565c0912171d05cd4565e232e169707ac4465e392e04d90b4bc14ec1ed60e9b02044725e2e3a0bdb075d83a642a2e055505fd815ac153604088a8bc28241ffe053902fc83d2408a20ff1054d815ac1d0e0fc70cba47f9e3d4a04e68bf3c282414160fff07798399c0ace0b6707b38139c1f560a6b02b583dac15d60b9b05ed83aec15ce0a4705fd83a1c1f8e053b02cd8173409b20f59028e83874143a1ffd024483c2c1fba041507f8815541ce20f49029c83a640bf20f6305264729e08020a09051e8282c1ffe14470af983d6435e60f83024c8160c16320a990770817841e120af307338159c16ce04e707d5829ac0ad60aeb028d813ec15ce0417055d82a9c17f60fc702cd8451c0a161247050e8168c097205950e2382f2a228f0a0b078582854174a05548923c2f74388f0b9d0eea4511e147a0bbd051383eac1e360e6707798442c1d9a04088cc3c28f41d7a05bd02cf8297c3aa512878e8d8421c0b3e0a5f08f54421e08020a09051e86fec1c6205310580844ec0ace0f67053583dac1db60a47029d813643276042d05fe83da237f704010504828f41416163b02c08140415020b09089d8399c0ace0b6707b38139c1f560a6b02b583dac15d60bdb02c38289c15ce0edb05bd8291c17f60fc7029d8166c09b20f590c9d872ec1c3a0f0b0a9d811940aaa0fe502f283a6239770a3d05ee874ec177a0bfd02e681334155a0ff08e9dc28f42a770e3d07b4464ee1ca60f68889dc3bcc1ca61c2a8b1dc28f421561bdb07d5810ec1cce0f59057983e0c33151bdb850582eac17360587057384e6c25b60ef30d8d8669225b7040102b382d9c1ece0a6b02b583dac148e0fc7029d82f7409b20f59092d83e041532158a892dc100414160b41026082f34145a04cd05298588227370a090505814741c3a04890785810543636056705b3829ac0ad60b7b05fd811940aa91b1b8579814cc33151d1b85058137c3272043b051d838ec0a760fab0535815ac1ed6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfab02b583bec168e05c7073383b9c1de60af302298394c1e163091026582f727c730401051e8282c210e39d90f878e04409b20f59058c81464177a0a27079383eac15d6055b05d38399c09d60ef307c082d040a820f5305c58162c1c923ad09cecc1004147a3b11026c83d640bfa0b69028c8438a75b30a3d0f878e0441eb20b1917ac4b3660a4e34a10b7f4936647320a3d1dac87c3c70221af317acc2ef4144e0fab0c594ed6669420bc305138389c0a4e0f270cc983eac14d6056b057583c6c168e05c705638116c1dce04eb020483fc470d22c311ad04d1665e3237990f808c7a250b316ff02b58116c38a2239919cc4de66155e2b19074b813443f8133999bd887ffa47330fc30f598ef425b33058b18484d66608621d710bce4e66608260ad107468113c149e0e17028b8115c09ae24e8954cc2824336e048905ee82e6c08b60fab02b583c6c168e0e6b191082a725e330a6f1d0c8385c08ae1d70958cc38240a5e0aaf070b83a5c1eae0b570eb88162252330a3109ea82e3a42330a09050583c2c0b16200905ee4e8661c120a6f07b78385c1d2e045702eb85e740861381985f186e1250330413056883a34149e054f028b83a5c156e057719144cfa661d231e90297812bc1c2e049707ab8143c76d131e99e608382a43d339c10d5288ba41c2e045702978af0423b21b709174c3d5c14de2bc10cc186dc249d30e09056883c546f1130e9853783dbc1c2e0e9702078175c76d31d5d029a4ada616ba057314c485bc43aba1c730777495a6147a0a0b071e814cc1e162c01057383b9c0bce0fab02b582bac1e360e6b0b024b1a639120bfa9a34c15941da60e449c34c282c174a05a5078582a7473a12fa982738eea415d6059a9dd4cd90461012ba99b5489ca45d5211a5053786f54495125a98785814cc177929a98bf883fc2635305a50244486a608260ad10bae4baa61c4625289b54c2b3c0b9e0fcf070b83c5c1d2e0457056b82a5c6a5124a982b783dbc1e2e0e97058b8175c6a512f2982ea845743ab92729829782abc1c2e0e97050b83d5c16ae35298d528d0824a530b23073e4e4a6159e05cf07e78385c1e2e0e97022b82b5c152e2a298d528af02645304391114c2b4434c53c298505810ec0a760fab07b582b9c1ece0ef3057983ccc15660f0b022987eca57930e09070583c54092a058907ab8175c1c2e0e97029783dbc2db20b129764c28041fa204310760861740b4215d9098e839dc1cc6051718848123c09e930c985008b9241fa204310760861740b4231490aec4cd2640920a0091a4cb9241fa2043102888617417321a5918a4c4c7414ee0bb90e394b92608ae055705ab86e741c2e0497074b83d941eae0a7705378143c155e138509724812657e204b5075a8dac26f130589024883f4277130ad505ea828d41c6a1b9d07e84b6261f060bbc9ac4c3b8c14461bfd07094a6261c1604d702eb8145c1d2e05ef07b7838ac09152a89850482e6c1eb63c8985e48122259130a0905058171c17ce0bdd022582e741f3a1ed09784c3d5c4ca20e1705118ab0256130a9115f8817543aba0f5708ae8385c0826052f05894c42614020e09070582e841d420e8d05278393c0a2e0497026b839bc146e0589024582b74152a0a289004c2b240ab93ff1820082eac1d760f81028c83be257e3056305488f9c475e227b107e88f1841dc60413022b8295c57a20e17028b8280c50c13af185688134456e232c1058983b8c1e1a2bd102018280c141a058f07c78385c1d2e04b7023b855b256e30e09029782cbc1c2e051707ab812dc1f6e0589051c82d941cf13e7185008382471a233b107e8828c415a20b51026886174178217dd053c82d941472058902db8125c1dad37b18f878e0424f63056305488560c162533b185db83edc1c2e0517056782cbc6d220ee305894c6c614163a31072e872cc0aa936b182b182a44141a058f05c783e3c1c2e0517074b83d5c096e0a57023b875746c613f318b7f815a40ad604d9022d8a4c256630f1b021d8b742466310870f59850cc288d3531829a83914726305c502224a4c60876053b07d583dac175610d29b18c2a4414ca13a29d18c282409920ec902e48f24417b92c31820082824141604c902448112409620bdd07c08172c1ee2055c9de8cec4445012bd1873e872744d8123d1820d83c6c28712dd187ac8bb8409b125d18719817ca73a30a0905138149c1f56056b02e38116c7b420bdc9d68c2824144e052707d5815ac1df6045b0e0849346214618fc9c68c2d5c52a20e97051182abc65812f5185678173c1c2e0f17022b82b5c684123518be083c4c159e18a1070b8115c68412951822b82d5c1c2e0e97056782abc6d21265187ab82b5c1c2e0f1702978173c6d212c5185048282c2dfe258102b583c2c08b60bfb07f2852da6f230a970e5883a5c0a46113099c8c285c152e0e17074b814bc1f9e0e7d029183e8c09252191850483c6c0b8e3a909b48ccb040a460e7c9d48c2f7408120ff1025887ac279230a090505817740a3a0e1d09cc8122261230a09050583c2c153a0acb05248155276230a090505810ec14760e3b029d83eac14d6056b07b582b9c1e8e0bfb07e383d9c1de60af3022983c2c09960acb05ee8155414920a9c9c08c28241416043b071d814ec3f660fab02b583dac31e604c705fd83d9c0a160ef312808e7861716058b02aa82f740b92055c9770cea84080136e18ccc83f724dc32ae105044eb86154a24a09570c2e6c1c8e2ce102444f38609a20a289670c15c44c8134e18bc88126a49c3051d055883f3251c30bab073583eac0ad605c70773810f467420fdc95b0c2b9c1f8e2361821e83f7414120a0b05ce83e742d6129618200828240912266105cd82c842f31266185048294409120feb053583e6a78c3056305488530c2b0604929c30c29dc1e092861825b83edc2ad9206187728e1027f430a090505865c4328927a18293853140ad6165899d0c28243ca20a0a9ed0c397409112da18dfe841f26b4304ab1a508155430d20a2698d0c2a5c3102) (ReplayFast.packedGroup 6 0x33ed02b28756277db0e0905aa862e267db0e090705814d41cca05650a56497b653da2eec9cf6c1534575129ed85a68e4a443d121ed82b18ac227ddb054d17d64bbb6354a3aed050988bb275db1ee109a487c640a2522ed90768c9b41c2e0acf0bd4811bc092e0f371b60483b614020e0b0bf48398c1fe617a9056783b3c0b9e0e17028b83c5c0a6e1ae9052782a3c0ade0ed9053083e8409ea048b021582e3264db05af123682b4c08152c6d850083b042539246d829b838bc3dd1286d82b182a443385206d82c88a5042dc92fad873f89eb26f5b0413078949eb6167e35409dd6c115c16ae0e17074b82b3c155e16409ad6c28041c120be107f082f42635b0a0917468bd34765a0fab05cd83d6c080e05870723812241e9a0a3d023f815c44dc20f9d02d682f241706045107c883ed2765b040107ff83c6c0876057b077d8171c47a20ff102aa8380416820ea5026c86564645a0b3f111683dfa645b3641023f488b614120a3d024483e6c08b60a6b02b582c6c0a4e0af105de82dfc15fe0e7f078f8117c097e057d07be83f4c5d9a0af505c2878941f1a044d15064bb36177e2acd05ef83a1479992acd8fc482e94173a2a989e66c282c08ca0bdf054583e2c0ac6043d07c68d62449a12f4d820082824147a0a0b07ff816541fca0be51d688122417360f9b022d8396c1f560a6b02b582bac1e36043b025d88f4416360e6b02f383fc41c020b41159883c2c15e20e590cac82de4177a0b3f078f8117c1efe2f2107be82df417be2c8905c282994163a3ca105df4ba361c323c8c9b46c10040812109d07f84aa3614120f1b077d85a72791b04011f8683eac08360f1b021d810247e420e589f86c282417360bbb053d812241ce2330d87c2850a2461b0fff05bf83d7c15fe0b3f073f83c7c08be0f7f025f83bfc0b560b8502a68a8365c8a225507df8a7d40b8e0bc707e38109c1f560a6b02b582bac17560b9b057383b6c15760fa707f382a6c1c760ffb125a89554081129f5909a8c7d608020a09070487574496a050905c483c740b12043d05ee813440b3a2475020483fc40962047105528928408fe04f107b8828fc1f02051505d5839ac14520fab02b583f5c086e04bb077d82e9c17ce0ee7070b8145c3112052f0767839bc3b020bde923ac282c1e36049b054d83a6c1f560a6b02b583dac17560beb059d83aec098e0ae705ad83b6c15760fa707f382fec0a76188912aa82f64682a0f0b07f282e741d960af914908f952496b0a09051e8122417ca3ae1023f8d9040ae20f9d078d83eac080e058707238aa241e9a05ad07c88b38417060fb4909ac2e6c1f36045b052d83eac14d6056b07b583c6c08760f0702dd839ec140e05470563839ac1f760b87029382c1c1e9a0f7518ea810f43c4a0fdd058e83c74241229611f2a4c75608020a3d020483fc456623555051f83c944942047f07b883e0414820f4105a08390432b21e6307e983ed40afa0b7d0a37810341c2e05dd02d7897441d59355587728fe024aab04010c44812c41f0205190b1c4f9561416047f02ae892841d960f250d60828fa44ab040105048282c143a1a050c09810f417ba2a9505cd83e6c08b60fab0535815ac1e3605bb0735810241fe23221075882ac415920f8102ae8a5840a320fe5076582fe2552b0a09190a83c6c09360a9b07d5829ac0ad60f5b02c382b9c1db60a4707f382fec522a110302e6893840b6a0bb502448578c63620f68948ac282414160b9d07ce83c2c091212f1055883bd4145932158504810241fe20ab10f584d0561f4a12f107fa83922502b3f8507c6811346d0a25c516e2815ac08b60f7b05fd83b1c1f8e3bc502e18d28417860a27071383c9c1f560a6b05758106c1e360e670533813ac09e60e33025f83d7c1cfe0b3f078f8117c4f8a0b85057f82dfc14020a0914a283efc688a040907f883cc408e22c3102aa83a941f12048902d88d9041ce20a4110c883acc08fe0a3f022081074163a0b4b053a82c94154205a10232838e4414a0e1705a7814bc464a28250737815bc16de0517078b8125c17ee0a4f02e783a3c1f8a04f5056a83a34151a04930771811b41cfa0a330281814b2414b0acf0537851bc362a1f0108d282e8c23120b2e9192c2d3c0a5e28250737815bc16de0517078b8125c17ee0a4f02e783a3c1f8a04f5056a83a3409260ee3073e8380c0a060b2c9412c382c3e02048b024982e8c0866156e93e2c3ffc1efd3bc587798f1e4702204d91bdc83d625b8b052705b38de124b8b0401050583ffc143a23311a5082f0c1f860a2707138149c164e0f270fd983eac14d6056b07b582bac15b6044702e38399c17ce05bb02d38299c1e760ee707c3813ac17ba04f313c28f612528b0b8518a2cd1145c8a26851a104b9161eae0ad702eb8385c1e2e0e9702978173c1ede11a49a22c2c5c310a1cb09c22c13543aba0fc5096c8135a7f0b1da50a628de1669420ef293c2c282c56f23e7905ee8a01409e53d8585ec8132c6cf204e307c0881840a320eb3072c812b43095368585b0892124d0b045705ab8385c1d2e0a17053782abc3e0223509242c1004141630051a5083bcc1cce056705b383d9c3b4a0fab0535815ac1ed60bab05cd83d6c16760ea7057383b6c1fce0fc7029d83e040a420e210510815645ef23d7905ee83da47cf2280588b187eda600b0401050583ffc144e0e27029383c9c298a0fab0535815ac15d605c7073382f9c09b605bb02d38116c1e760ee7027583bcc09e60f8105e1829641c420a2117bc82f7456f204cb05ec8138c1df12f798504817741e3a1d891e444ade614160bdd1f3c843427af30a3d07ff838f40ad20bd90f148ffc41fca04e29f3cc2e941d46044a9b3cc2874176a05cd05ee812b40999227985c583d4a78f30401073383d9c1f560f6b05d5814ec09b20f5905b48c4826f730401051e8282c1632051905de8289c0a4e0f2707d5815ac15d60f0705d38399c0a0e04eb077983dd41f0204c102a083d4c163a0e8b0206492e6147a0a0b051382b9c4b5120b9850582eac1cd6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5430244816c4164a0b4905f8811c4708a268b070b8285c1eae146f02c48d0841f620e11052b85d242489268b850083e5c08ae0e37057b814bc14620b13103683f045b39288b8e39859f2611729f3029f82efc1f3e0a0b130582c2c0b3e0bff02558149438060e6705b38139c1f56056b057582e6c1f8e059b0fae4982e16be0f3f077f8117c163e057f053f82f7c1ebe04bf078f82cfc095605250b5e8e7b41dbe0a8514e98b36447e70fab02b582e6c15ce0fc71fd04e7ce0966055c94f9c14fc163e0a7f07cf83cfc16be045f027f815fc177e0f5f025f83c7c167e24f39cf683b7c345230f385d5839ac1f56056b02e38116c1dce3fa095b9c39bc16de0517024b839dc0b6e155892b9c39bc16de0517024b839dc0b6e135c9739c3e5408aa0a55072a865c42ed20ae702f383eac15d60f1b1c39c396c50e70ff112e98102240e70fb3051f4fece17560e6b07d5815ac0b8e045b07738b6ca47670425027883fc25b670e4d1fd082efa4b670eed1cd9cbeb4346225ec98d9c17f45b1121b38208816941c912eb382008d284785204d907ac82d042af122b385058fb4c1dfe1a45025585af453a60fab028d82e6c144e0ae71a50868bc7466049b054d8166c14d6056b057583d1c17f60fc70273810f47f420af316cc83bca7467040107f8810244ba6283307c082d0477a63c290cdc4a0ce08020a0905388128409120f5902248566277a7040105048380416820af10cdc82b246dc125d382008cd4c141129d3959886374314634a09f69c100414120f7319c9828fc1e4a2b93079683db47aa60f95022a865c42ed20ae702f383eac15d60f1b072d83fc4081233539b208d40409113d538200828242d7a3c5307f8810246442364107b883cc41f7e0f81025882d04091231ad14294f14e1e360a9b07d5815ac17362b609429c2e6c1f360fab0535810ec1fb60e590cac83a6257272a93023f4ce4e4d26047f07b6813c41fe20f1b054d83eac0ad60b9b057383f1c32e223609349c2a9475270a251549c900c457a0ae505aa8135445461531138983d5c2c920e170776814bc417a0fbe9389cd78c6c262a131c6e813b4234a052f059783cbc1c2e0517078b82ddc1dee0faf18b14d84e1cfa32131c6e8a84e49420fbe9909cb04c1f7e0eed17d64b04e09da1a050b6988574234a0455029785af4087a0fdd070b838740a3a1d25021783eac6f462b309af1c3e345e7a052f059783cbc095e0aaf070b8145c1e2e0497074b8285c096e0a7705bb83c3c089e042f07db83bdc172e0faf028782d5c27220b6d077683efc2da635a305ef8e98c087e1fff17d18c58e0afa15e3053482f4c148a393102f94e98e1c160495070a8122c147e04450c7f8de8c1cfa057d02698578c14d20a4497d1c39f46f470a3d0781811cc1dc604750b8983b0c09fa14889ad1c868c14720ff90e60873b41fa121a39436813d468423b431636829a428de057d0af148a8e159e0ecf02e782f3c1c2e0517078b8125c0b2e0457071b82edc15ee040f0297816bc09de043707fb8293c1e9e05ef056b83adc151e04f7112183e345b8605c302918d30c1f7e0eed104e828fc5046210305ef4a08e141216ff0c7f815ac3952045b02d283f4c603a351d024482d241d292dc387048382c698204930789828ac09160a630525813d40be60e730736829b4151a041307e483a52698705c302918288c09da16d3026c8b50c14d204f51ca18ed0e1c12124302c483c442e5a1e8296a1c136414d22e431ca1c2f7c31fe1fff051f83854087d2e4382b1863f408f21503051c4a90e148a0fb1020c4890e1c1623830d0183efc71ba04ed0d028124c1e26215d0515811540916043d053182874177d238385048382414160e0b02e18148c46060bdf0b7f815ac08b60bfb07e383b9c32e2055505d2816941e16048905a582d241cba048b02c483f741da60b6d027682fcc1f7e0bb11a9848c0e1c72054d108183efc09da1a051ade8115442b9210387768a474413a043f051f838641eb2043b07d5878a41722196d02184900e1c120e0b072a81214150a043f05ef8faf43aba317d05aa83c54092a0589024583c441cc624fd056783b3c1c2e051705db8103c09de05ef073c8a474080a0fbf087e83e346b7924fd8a988cdf44efa0faf114e83c5c080a0f2f028949df627220eed1ade83efa66fb0f8d179e8eeb4165e0fd1028b83fe41f6e102898beceef440fa2c7d0a988bcf40a5e04af070b8125c1dde050f134e4b1f6159e0ecf070b8145c081e05ef134e481f66b7a0fbf07768d674279216909ddec16bc1f5e0e17078b83bbc1c1e269c9adec13b4340a043d050e82efc169a33489f5ec3d5c15ae0e17078b814bc0b9e1531095848af66e7a0f57056b8385c1e2e052f02e7854c4394920bd979e8e37423492f3d87c6846926e7b2add02e1854c4159e0fcf070b83a5c08ae040f02d782a5c16523fdd073087574144a05350752880f41f7e3c3d07c68d082787b1a290276839ac2ed2056b07ca8116c51c1203d87768ec727fbb27dd07df83bb46b3927dd8276828942da61d5d07048382c0a6a0ea5162e8399414ca056502c482f7c09160b490c7f82d2c79012add91ce83efc16523b9d05128dd741f1a38dd82768681442ba0455021e828747b39375d9a2e846940a5e04af070b8125c1dde050f07058757467da053505f18688242bb0a0b162e810f41fba0e1d0ffe848241f561bf1077d858c258bb0f950d824d176159e0e170207814bc09260f130705875740a6a0e4b08e04ee761cc22b9d82a68c512673b31a1159048e761dda3eec9ecec3934177d2d9d87d882d126b3b153105678173c1c2e0f170207816bc15ae056f1d8e49a76090a0a85021f8887417bd229d8705816bc175e0e17028b829bc1f6e10290245482761c160b1507398122c15a60bf29d8ec382c1fa60bf305d98122c0aca3b689a8ec3824152a0b15099c4a4761c120e0b110e82d54092a0f1502458162415a60e630944488761c120e0b029a82d941eca05890d3c8122a603b0e0b07e98efb40a6a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe3d0229817f41e160b59026583ccc17ba0e99078e83c8409422a889adbcacc4345e0fab07df8f1ac17d60b3b075d82b9c1c720bd9111b8a75c08120ff11759828fc726e043f070a82b44082630c90eae83d5c09ae0e17028b814bc1cee0b13078283ff44a6f0f990e4e4e4de14120a0b1d6c8a05408a63c79078582bcc15960f4b096b8fa82446f314511a0814bc165e0aaf070b8145c1d2e04b707db82d5c7f4e043f051c8eb640afa146f05328b1b25baf0af51ceb887b417bd39d785428936253af0e9b02cd87a8c1ed60aeb029d8139c7f760f58956bc382c0b360aeb027382bcc4ad20ab30545828fc14ca048b070a8c3a25eaf0a3d05058bea41de60af3025982ccc177a0453078582b9c1dce05e707d5815ac15d60f1b07358e1ca4caf0a09070483bfc0b563be705d5839ac2d7a0fab02b583c6c150e05c7022d810241fe20f3102388825c159e0ecf02e78f85c1c2e0517078b81214150a0597022b8103c1cee0ad702b7810fc17be1d5d15c98510439da364107e8812241ea214d0904bc54c41ffe050d052682bd46a2e047f125083efc642a0a1d05ee4d45e42420fbf1d2d88d041fa60a6516d04f85e14120e0907678173c0a2e0f17021b82b5c0ade1d5d15c98d90409120b8902248aa340b120bdd05728167479c13be79fb382efc1ffe050d17848757457e20bdf05428e39c0b8632c102978385c14de2b93115982934150e0e8707d5815ac17360a9b14394e39e75d60fbf0b698fcc431bd3f67857a8d19c2a620acf07678173c1f9e0e17028b83c5c1d2e0597022b8103c1cee0ad702b782a5c3aba39db114381214150a043f05ef873b42b45346791d381214150a043f05ef8819e775a3fa797228104c15a21d5d07e88c3241e222bc891d3c100414020a3d19fd81134628a2e450eae8fb1c159a0a1d0b698681430260bdd02ce8b09c6f5a2341021f82f7c461a1fff07c983df42bc60a69073483e040842185d02e08c49c08fe33bb1d49894ec14de0ea50a3e4c49e1412322107ce83c6c09360fab053582e6c16b604890558886ca584f0a01076e814bc1e5e0e17078b82c3c1e1e044f0567829bc099e0faf027a8ae4c1e5a05ed0c0883fcc091a058d0261811840ae93ec7851e8382c1f7e2fad186d83bb408fe2341029782cbc1e5e04af05578385c0a2e0f17024b83a5c096e0f0f022782b3c14de0fb707d78143c16ae04f51f038a61c1f560b9b02c38391c50e60f4d054d815ac1f8e3b8705de83c0c09060a83073e854841f5a05d30545813c40be6207302454ee1e14020a3d02be83df428de31f505e083b042e5a043e94c3c3c6c0b8e23b31439828fc426a043f020982b441c2a23489143c170c2a620acf07678173c1c2e0517078b8115c176e040f052782b5c1d6e0a8f02b78757409ea2b931f038289c1e4e0fab0575813ac56613e07960382eac42420fab07df810ec61b604d905348efea580f2b3107d582e6c50e60e9b07b5814ec09b20a691dfd853fc17bd3bfb85328afee7686053499fdc9e8461e62a5b077f83b7c0b5622fb02e1854c409b20f5902e78bb841e2e3c5302b78ea4c08fd22fb9159829bc0ade0f6f070b83c5c1d2e0457057b8103c0a5e05af07bb8173c0bae049307898757408020a010704828f4628a0ee3073e815f408c60e0305de82f7c0be61959073483e040842185d02e083b046a620fd1073285e727f770a3d07798c6cc15e527bb877982bcc1e66211899ddc2824147a0a0b028482ac40a3a26db020482f741e36049b02ae83eac14d6050b02c383e9c39e22c3b077e8154a6977197d1445492ee147a0a0b05d5839ac09d60fab02b582bac1cce0ee707938d2841de60af307298294c4b51253b9f1d82f9414e20555163483fc27c770a09024482e6c1f560efb02aa83f9437e2055d05ee4b0ee1562051d02048d3841799283b850582bd47f422815022688cac1f560bab05138d2846656045307858b1441fca117e9cedc1534684129db85a68af0263b70e0b0776857827db70b4d15144bb6e169a3929175449b6e2ec60a09078d8126c1f560a6b05cd8161c148e048902668938261b70f9f053f815fc163e0bbf029f8e96c1cc20b3f079f82d7c08be0f5f025f83c7c49e60f8d18a28288c2a62379117a84996e73da0ede9d2dc2d7c44b52a5b821d88fcc1c75225b879f82f7c6536044d0b5e85f240b8e0fc707d5815ac17360a9b14398117c1ebe04bf078f82cfc08fe0eed05528ea6c08b20a850b7f8ae4c0b860a6f08fc841a27537132912d983b7a6537045f07af812fc1e3e0b3f1d0d8e7b40a9a0edf05428ebac0b863ed30537839bc1c2e05170297816bc1d5e0f1307e982a9417c60ee31250817cc08fe0b7307a28f54a74370a3d07c68e7b41dbe0a851d758170c5c8a0fd305528928408fe39eb021f88c341efa0b5305d383e9c1f560a6b05d582e6c093628729cf5cdeb40a5e0b2f070b8145c16ee21a9077b8efb275d716ff02b58116c6ad60f590c7f87ffc14320a3f021f82c941c2a0ad10209861cc56e61eb9070b875743c3a052f16b5c54c42349356b821d814ec1f560f6b05d583a6c154a287315c9811fc0ade24a11935c3c5c0b9e15309e35c2824348a308b07c682efc089a0b5f079f83bfc08be0b1f029f813fc0afe0a7f07cf82f7c1ebe04bf078f82cfc095605251cf683b7c150a2dcb166c815ac08b60bfb076383f1c46560fab05d58289c6942332b02b487a8c08120ff116188155422fe31a89995ce04431bd232b8200828241e36043b05d38399c08120ff115e582f0c69420fc3071383c9c14d60aeb07ed813ac58620555154682e94091223d107a9839c414e20b41072c8a0541d312bcb851e813641de605fd0c594b72e1cc21a2905b08c5141756046b0735813ac0b860fab0535815ac15d6041b078d83bec0b8e0ba7073382f9c158e045b077383c9c1de60af307c9838cc5c960a09051e8282c0a160b1d05d2847c417ba055505de8172473e52e4b85048382414160f530785815f447020f330265872741d4a05a5051f82f741486) (ReplayFast.packedGroup 6 0x31a11e5f8ac8286430af52a90812acda430f5f07ff989041efd552187ff979041f1a0f7f07af82c7c1f3e0b3f057f839fc16fe04bf078f8117cc4820b8507b983894a44205c31a508ae741cc2339f1f9f54886a0420a35179f868a417560e6b027583eac0ad60aeb073383b9c1e4e0ef30579905042cdd502187058aa7c1cc21a2905b08c5141756046b0735813ac49760fab0535815ac15d60fbf020d83c6c0b8e0ba70733816ec158e0a67022d83cec1dce0f27077982bcc437e0f930719811fc82820a3f2c60838d409aa05d50eae8f1ac61d20f57026b82b5c1dae0e17028b83c5c092e0bb70297817bc0b9e05b71c0c8122c1cc61b23058956306147a774105de83d4c1e060a8b0e4e86c5414060ffd070b86852ee830a09051e8282c1c7a057d07598727409960acb07a58150c17ba0f1d0244816c417e2047107a49650415aa0bd51a5d5650678d63e8f071c810fc17b2048502fc50506147a4241050557906167e0fff07bf82bfc1cfe0b7f078f8117c1ebe0b1f07cf812fc61e65c40b120de1041dfd4241855983ccc4d7d5c418512868a4c8820fd52a20c28d45e7d64418d148b6fa88832abf05795e1060b5604bf38205a106503204d51ccc5c10616fe2bff378082db4170a0f9f022f82a94167e0aff073f9ce041e3e0edf07918e6cc1f7d7381822c83c7c1f7e04ff079f82d7c0afe053f053f82c7c1eda0a25023f92604dd022b92a4c0c29bc0ade0e17078b816bc0b9e15311cdf5ba060be21a29023582dac14d60f6b073d811ec7dda05230a988a9fc2a620acf07678173c1c2e0517078b8103c0b5e04ef02f782b5c0ade1d5d148e810fc090a373d104e8cc34147d6f01a5809dc029e03045f1cf65dc06167e0aff022f83c7c1cfe0edf02c28e7b29603057f029f839fc16be5e01059f8117c1e7e0aff078f829fc163e0f9f027f82e1490020e610d148c3cc7f660bbf380095002bc030f8d059f83c7c08be0b1f07cf83cfc15fe0a7f027f82e14e0024201073092002840331450511854c46f220acf0dea8e76aa803339d0511854c467220acf0dea8a76a90030aa51adf5c0061eae0ad702eb8385c1e2e0e9702978173c1ede2d6a95ffc2bfc6efe153105678173c1f9e0e17078b83a5c08ae0ad7054b814fc09fe0e7f07cf82c7c0afe04ed053f82a941e7e0b3f022f83c7c16be0b851adf8398473b5377f85c2829fc09da04ff079f82cfc08be0f1f073f82d7c0afe053f058f83e7c73da0edf05128ee74210a31be953fc2b3c0b9e0bcf070b83c5c092e0e37057b816bc0ade04f707e982fcc1c160e7305d9811140916056515218d1a25b7f0f5f1adfc12fc170a2a9e9cdfc5a443bb231da98dfcbcfc553d21bf851e8282c166604b3135fc3c2c08a60bbc955fc282c087a18d107ee4f2fe1eae0ad702eb8385c1e2e0e9702978173c2ce53f3f8d228aa7a5e7f043507aa8ce7c747e2d3f106f8d284154a0efe969fc1214150a043f05ef8153408260ad115f88eeb45d920f1107e84e8fe0b8620df024282a14087e0bdf02a68104c15a233df077f854c414460acf070b8115c27ba051107e84cf7e147a0a0b0592828fc785232df057983bcc15660f3305de817f408a60b59078581314535132df85048399c09ce0fab057582eac1736059b134f83fc241bf0401051e82a941dfe0b25051f8f0a409b20f591fdd83c6409320e6705de83eac16d21f9890afc2bd41c9a3b9f055283bfc49b23e3905ef810fc164a05630209828fc16263c2902978498c1eb20e1707688286470c13b9f85428afc417bd339f85048289c0a4e0f2707d5815ac15d60f1b022d813ac164a0ff1051f89a7e1ce2368d02444aa7e73da0edf0512892bc7c5e0a2707138149c1e4e1ec307d5829ac0ad60aeb07c683c6c1df60a8702e382e9c1cce0ac7022d83b9c09d6040907f88a1cc2ff20f310238811fc1f7e2aaf07b98a5bc15aa0bd5071a83aac3e021b9d0537839bc0ade0b6f07b78385c0a2e0f17024b83a5c176e0af7073b8293c162e05cf02db83a3c0bae0fff02868e76c149a2c31057a813d456de0fc3107782b4408263b6f12b9483be1416043f02428a05444f205549db7ccb3c14012b6f87798ad3c1f262ccf05a282b4444520eb91dc44a5be1416050d16eb8f1ac14ca206f02e18acc41de60485108c810fc0a160ad1020983d4c641e057d0e4e481be5c8a23410eae814bc165e04af0557841f41c2e0517024b83a5c1f7a04b707878113c28de0fb7028782d5c09ea0be915fd4aabe1dfe05ab1d4983bb45f5a326b02b7492be0a5604ab07ca811541caa197108428b9cc1dfe1769057383efc08fe3a93077683f4c1f560a6f15988385c0b861d609f17c15341402265707b98d2845eae047f1e2782b5417aa0e35075587c04373a0a6f0737815bc16de0f6f070b8145c1e2e0497074b82edc1cee0a4f058b8173c0b6e0e8f02eb8143473b62b4f1327813d4599e32cf8568857643c823b889667c2804087e0a3902428eb6458da057d0220839f421460aa10b418ee22569f0bdf021c82a142dfe24d91114868bc0ad6043f12c08116c17f60ec707e38a0ea4c9f0a0102b182a44286a0aa11dc44f13e411e0bab0235839ac1f560a6b02b583c6c087605c7073382b1c08b60ee707f883bcc15e62bcb0238838cc090a0a85021f82f7c7d1f0a3d028682b44082627bb108c8c7dc147e0533186482ef43aba384502be894dc5c89208f82868b75c177e35b705ca81214150a043f05ef82b4408262067051e8a3dc1fe204711907872740afa0bbd137b85fe429b21b929907c150c1c8623f705cd83e6c1cb60fab053582bac0b8e0e6705638179c4f760a3f070a8e114469123f787058299463ee30e9098e8398c56d2048a98fbc28241c2a2bc9051f82e245a8126f7851e82ef41e061c9d07fe82c4c0a5e0e1707ab875743c5928f7851e83c6c15360e9b02cd83eac0ad60f6b057582f6c15ce0fc7029d8139c1de60af30719891dc177a24b9078182acc55ae0a8b052985754147e0b1505ae8a6243ab924778200828f41416))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x57e185af81434c9c249e1385083b7c1c4a69e107ff83d7c15fe5c613cd0829340b860a8707d582eac144e1a2919ef8d6fad3c36b2105df5278614020ab5075a829f40b7e047d056f838940a9a42e102e194284157e4f6107ef9ed84090a05df32b0868a450b142e1a85082afc68b20e35026a81754086a33e8b270dc3840a9a04bf07af8aea49e420dfeb870c2804169a5f6105d483ea4e6c15f61825f82bfca5414f61820982b44d08218bd303089ec2f6c3056305488bca452321702b9b0d8d84094a0ad8b1b0c38240a6e0b37070b83c5c1eae0e570eae8d662cac30a09051e8282c1756046b0735813ac49760fab0535815ac15d60efb02e382e9c1cce0ac7077383c9c694220b9077982bcc177a21bf02998e7841ea55c61a8309ca840b86050d076f94e84c8821a29021a828d41eaa0ed510af54186097e4060b030cbc643e014061850083824d7420be107f082a241d1266a105a68d6b477123320b5d0c117c167e0e7f15ce54e8617560e6b027583eac0ad60aeb02e38399c1dce0f271a5092282f3430b4d299082b5417aa0a35071a87c04373a056f07b783c5c1d2e0b1702eb8af02cd430fef050f8147c153e0e9f28508127ae5430e7f1cf654a865db629ed056a82f54146a0e350f8086e740ade0f6f078b83a5c162e05d71f6d5228688820ef2b850dac841dbd50a1857683c7c4f8a0b8505bf812fc9e430f5f057f839fc16526b21022f82cfc4cb56b21822c90c8296430fff05c283dfaa643) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb1f057f83d7c1ffe0f7f3208812ac167e4b2105bf91042c8230b2936905104616be0f3f025f814941cfe4011078f93c041dbd4011822c83c7c08be57e10730951046b7d) (ReplayFast.packedGroup 0 0x64110576814fc0afe04ff053f82ca41f3e)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 12 ||| pos 26 ||| neg 32 ||| pos 36 ||| neg 48 ||| neg 72 ||| pos 76 ||| neg 90 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 113 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 12 ||| pos 26 ||| neg 32 ||| pos 36 ||| neg 48 ||| neg 72 ||| pos 76 ||| neg 90 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 113) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 12 ||| pos 26 ||| neg 32 ||| pos 36 ||| neg 48 ||| neg 72 ||| pos 76 ||| neg 90 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 113)) (b8 : f 8 = false) (b12 : f 12 = true) (b26 : f 26 = false) (b32 : f 32 = true) (b36 : f 36 = false) (b48 : f 48 = true) (b72 : f 72 = true) (b76 : f 76 = false) (b90 : f 90 = true) (b96 : f 96 = true) (b100 : f 100 = false) (b103 : f 103 = true) (b113 : f 113 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 25, 52, 65, 72, 97, 145, 152, 181, 193, 200, 207, 227] := by
    by_contra hno
    have : (pos 8 ||| neg 12 ||| pos 26 ||| neg 32 ||| pos 36 ||| neg 48 ||| neg 72 ||| pos 76 ||| neg 90 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 113).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 25 ||| 2 ^ 52 ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 97 ||| 2 ^ 145 ||| 2 ^ 152 ||| 2 ^ 181 ||| 2 ^ 193 ||| 2 ^ 200 ||| 2 ^ 207 ||| 2 ^ 227).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h52 : (2 ^ 52 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h181 : (2 ^ 181 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h227 : (2 ^ 227 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h25, h52, h65, h72, h97, h145, h152, h181, h193, h200, h207, h227]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 52/2=26 by decide, show 52%2=0 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 227/2=113 by decide, show 227%2=1 by decide] at ek; simp [b113] at ek

end Packed32Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L1Proof : Packed32Bank.R0.H2 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed32Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L1Data.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b26 : CertH5.Sinz.extAssign p w 26 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, true, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b113 : CertH5.Sinz.extAssign p w 113 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (113 : Nat) = CertH5.slot 48 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed32Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b26 b32 b36 b48 b72 b76 b90 b96 b100 b103 b113


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  (Packed32Bank.R0.main Packed32Bank.L0Proof Packed32Bank.L1Proof)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (∀ z ∈ ([(59,false,true),(62,true,false),(11,false,false),(26,false,true),(37,false,true),(31,true,true),(55,true,true),(7,true,true),(21,true,true),(31,false,true),(44,true,false),(41,true,true),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(59,false,false),(62,true,false),(11,false,false),(26,false,true),(37,false,true),(31,true,true),(55,true,true),(7,true,true),(21,true,true),(31,false,true),(44,true,false),(41,true,true),(19,false,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed33Bank.R0

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (.fork (leaf 2348867587) (leaf 4496351235))) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 9329238147) (leaf 10939850883))) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 20341569134595) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311895646339))) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 40133315338247))) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 13745036271621)))))) (.fork (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 110512261111943))) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 110512261111941))))) (.fork (.fork (.fork (leaf 110512261177481) (leaf 118482109704489460334379140)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))) (.fork (.fork (leaf 42334217707533) (.fork (leaf 24740957888517) (leaf 112710479093893))) (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 1171471))))) (.fork (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (leaf 43433863553039) (.fork (leaf 25840603750407) (leaf 81605370723245044522893318))) (.fork (leaf 96217938927759) (.fork (leaf 96217938911367) (leaf 113810124955783)))))) (.fork (.fork (.fork (.fork (leaf 113811198828687) (leaf 120294539230241169366663302)) (.fork (leaf 1187857) (.fork (leaf 9346855575561) (leaf 44531361898509)))) (.fork (.fork (leaf 44531361898505) (.fork (leaf 44531361882121) (leaf 82208726765350394861289480))) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 45631544647683) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861))) (.fork (leaf 99516339626117) (.fork (leaf 122109329903209914249134212) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 47830836371463) (leaf 100615985488007))) (.fork (leaf 122713866609000723063652486) (.fork (leaf 31337759301653) (leaf 31337759301641)))))) (.fork (.fork (.fork (.fork (leaf 31337759285257) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 26) (leaf 154))) (.fork (leaf 2080612379) (.fork (leaf 3959660571) (leaf 3959676955))))) (.fork (.fork (.fork (leaf 3959644179) (leaf 3959644171)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555)))) (.fork (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 10671579275))) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421))) (.fork (leaf 51129237069837) (.fork (leaf 85837127663781805736230924) (leaf 88521223397517))))) (.fork (.fork (.fork (leaf 121506840682651) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 18144022454295) (.fork (leaf 52229017165851) (leaf 17044242358287)))))) (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))) (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615255) (leaf 122606352326811))) (.fork (leaf 87421577519247) (.fork (leaf 122606218076311) (leaf 122606218076303))))) (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342749201)))) (.fork (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049))) (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893777))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 123708011454609)) (.fork (leaf 125736550106432867944038544) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 1351717) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 55528088969221) (leaf 55528357404677)))) (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 99517413531813) (leaf 99517145063557))) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125906229436549)))))) (.fork (.fork (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 56627600613383)))) (.fork (.fork (leaf 30239724199943) (.fork (leaf 56628003266567) (leaf 88859811120685952419553314))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 100617059377319))))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 127005875364007) (.fork (leaf 127005875298439) (leaf 1384489))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 97318121824421)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92919941079177) (leaf 97318121824393)) (.fork (leaf 97318121808009) (.fork (leaf 128104984289417) (leaf 128152926073696271925018760)))) (.fork (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864))) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010))))) (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 24741897609229) (leaf 59926403964965)))) (.fork (.fork (leaf 33538124898317) (.fork (leaf 59927477723179) (leaf 59926403964941))) (.fork (leaf 59927477723173) (.fork (leaf 59926403915789) (leaf 59927477723149)))))) (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 1433647))) (.fork (leaf 34637770743847) (.fork (leaf 61026049810471) (leaf 34637770743823))))) (.fork (.fork (.fork (leaf 61027123585067) (leaf 61026049810447)) (.fork (leaf 61027123585063) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957)))) (.fork (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783081))) (.fork (leaf 106114751766697) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466))))) (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 1482805) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 103915996995749) (.fork (leaf 134702859460787) (leaf 134702322573477))) (.fork (leaf 134702859460773) (.fork (leaf 134702859460757) (leaf 131779851142528144019587220)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))) (.fork (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855638))) (.fork (leaf 135802505322675) (.fork (leaf 135801968418983) (leaf 135802505322663))))) (.fork (.fork (.fork (leaf 135802505322647) (leaf 135801968320663)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))) (.fork (leaf 35737953558553) (.fork (leaf 35737953542169) (leaf 35737953443865)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719529)) (.fork (leaf 136902151184567) (.fork (leaf 136902151184565) (leaf 136902151184553)))) (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924949019) (.fork (leaf 138001394393243) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 138001260109979) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))))) (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 35738356146207) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592289) (leaf 8657575999)))) (.fork (.fork (leaf 4362575929) (.fork (leaf 8657575997) (leaf 4362543153))) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 8657575985))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))))) (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 1613893)))))) (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013)))) (.fork (.fork (leaf 55531042021381) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907571875973))))) (.fork (.fork (.fork (leaf 125907840311429) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (leaf 98531217785703672605851654) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127007083520135) (.fork (leaf 127007486173319) (leaf 137221566992414602499211398)))) (.fork (.fork (leaf 1646665) (.fork (leaf 57729259987013) (leaf 57729259970569))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))))) (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 119310502125765) (.fork (leaf 110514274869385) (leaf 128107668906183)))) (.fork (.fork (leaf 119310502125705) (.fork (leaf 119310502109321) (leaf 119311039013001))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))))) (.fork (.fork (.fork (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114897932))) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 130305886871693))))) (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 122609439695047))) (.fork (leaf 131405532717255) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 62127843434569)))) (.fork (.fork (leaf 62127843434513) (.fork (leaf 62127843418185) (leaf 62127843418129))) (.fork (leaf 62127843385361) (.fork (leaf 114912858317001) (leaf 123709085573325))))) (.fork (.fork (.fork (leaf 123709085573321) (leaf 123709085573265)) (.fork (leaf 123709085556937) (.fork (leaf 123709085524113) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 140848787191137255437123730) (.fork (leaf 1744981) (leaf 51132995624981))) (.fork (leaf 46734814781461) (.fork (leaf 64327135158293) (leaf 51132995510293)))))) (.fork (.fork (.fork (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 1761367) (leaf 47834326425623))) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))))) (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 1777753)))) (.fork (.fork (leaf 48934106603593) (.fork (leaf 48934106603545) (leaf 48934106505241))) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 136904298930391))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136903762043081) (leaf 136904298930389)) (.fork (leaf 136903762026697) (.fork (leaf 136904298930377) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 1810525) (leaf 68725718556701))) (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890928845) (leaf 139103322218701))))) (.fork (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601378972) (leaf 1826911)))) (.fork (.fork (leaf 52232641437727) (.fork (leaf 105785658228184424664186958) (leaf 105785658228184424664186910))) (.fork (leaf 105785658228184424664121374) (.fork (leaf 123710025162959) (leaf 140202833862871)))))) (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862863)) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699514015)))) (.fork (.fork (leaf 144476007398866557538582686) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))))) (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6913024035) (leaf 7718396003)) (.fork (leaf 7181459523) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15369789603) (leaf 15504007331))) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787))))) (.fork (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133)))))) (.fork (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 134705812644067)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))))) (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876711))) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881))) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497))))) (.fork (.fork (.fork (leaf 66528037642313) (leaf 62129453998121)) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835915945)))) (.fork (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 1925227)))))) (.fork (.fork (.fork (.fork (leaf 61030211084387) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 62129722466349) (leaf 139104127590605)) (.fork (leaf 139104127590573) (.fork (leaf 139104127393965) (leaf 148707174052606756505026732)))) (.fork (.fork (leaf 1957999) (.fork (leaf 62129856897103) (leaf 62129856897071))) (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140203773452463) (leaf 140203773255855)) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 70926084202605)))) (.fork (.fork (leaf 62129856946257) (.fork (leaf 62129856913489) (leaf 62129722695761))) (.fork (leaf 70926084186193) (.fork (leaf 70926084153425) (leaf 111225898279995991999184944))))) (.fork (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 66528306045013) (.fork (leaf 68727329300565) (leaf 68727329169461))) (.fork (leaf 112434676557187077582389300) (.fork (leaf 139104933028069) (leaf 139104933028053))))) (.fork (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (leaf 136905641074869) (.fork (leaf 139104664461493) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593014) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 2039929) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554777) (leaf 136905775456473))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8389615731) (leaf 8389615675)))) (.fork (.fork (leaf 8255332459) (.fork (leaf 8255332411) (leaf 8255266875))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980598971)))))) (.fork (.fork (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293))))) (.fork (.fork (.fork (leaf 68727732019261) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 140204578889967))) (.fork (leaf 140204578889951) (.fork (leaf 140204578824415) (leaf 140204578693311))))))) (.fork (.fork (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201))) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))))) (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4210951)))))) (.fork (.fork (.fork (.fork (leaf 4260103) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))) (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))) (.fork (leaf 4325661) (.fork (leaf 4210975) (leaf 4260127)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292895) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))) (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4227373))))) (.fork (.fork (.fork (leaf 4243757) (leaf 4309293)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4358447)))) (.fork (.fork (leaf 4210995) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4227393)))))) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4243787) (leaf 4292939)) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4342095) (.fork (leaf 4211027) (leaf 4227413))) (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4260183))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276567) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813))))) (.fork (.fork (.fork (leaf 4227433) (leaf 4276585)) (.fork (leaf 4211055) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (.fork (leaf 4358513) (leaf 4227445))) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4276599)))))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4358521) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523))) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 4456839)) (.fork (leaf 4424073) (.fork (leaf 4456841) (leaf 4473225)))) (.fork (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4407695))) (.fork (leaf 4456847) (.fork (leaf 4489617) (leaf 4424085))))) (.fork (.fork (.fork (leaf 4440469) (leaf 4473237)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4440477)))))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 4489631)) (.fork (leaf 4489633) (.fork (leaf 4424101) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643))))) (.fork (.fork (.fork (leaf 4424109) (leaf 4489645)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))) (.fork (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522421) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4522423)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4555201) (.fork (leaf 4456903) (leaf 4424137))))) (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4407759))) (.fork (leaf 4456911) (.fork (leaf 4489679) (leaf 4407763)))))) (.fork (.fork (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4473303) (.fork (leaf 4489693) (leaf 4456927)))) (.fork (.fork (leaf 4489695) (.fork (leaf 4424161) (leaf 4456929))) (.fork (leaf 4489697) (.fork (leaf 4538849) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549)))) (.fork (.fork (leaf 4506085) (.fork (leaf 4407783) (leaf 4456935))) (.fork (leaf 4506087) (.fork (leaf 4424173) (leaf 4440557)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489709) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424181)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4407803) (leaf 4440571))))) (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707)))))) (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 483339))))) (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))) (.fork (leaf 13422911560) (.fork (leaf 14362001419) (leaf 14362435670))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794059) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))))) (.fork (.fork (.fork (leaf 1990795) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11678146606))) (.fork (leaf 12080799796) (.fork (leaf 483347) (leaf 1531923)))))) (.fork (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 1794067))))) (.fork (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10939990040) (leaf 95667712540696)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 117657945423896))) (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896))))) (.fork (.fork (.fork (leaf 15771828248) (leaf 10201489432)) (.fork (leaf 16308699160) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))))) (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 14362632278)))) (.fork (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003))) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))))) (.fork (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 117659421818926))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698266670) (leaf 123156980039726)) (.fork (leaf 11677818926) (.fork (leaf 11677884462) (leaf 12080078900)))) (.fork (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 109963242962996))) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080537652))))) (.fork (.fork (.fork (leaf 16308928564) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 14362001467))) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 15033172027)))))) (.fork (.fork (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312))))) (.fork (.fork (.fork (leaf 14362001475) (leaf 1794115)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))) (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 1990723) (leaf 1597555)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990851) (leaf 117661166649416)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526))))) (.fork (.fork (.fork (leaf 14362239062) (leaf 16309207126)) (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176))) (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056)))))) (.fork (.fork (.fork (.fork (leaf 1990763) (leaf 1925235)) (.fork (leaf 37850546188) (.fork (leaf 38521847846) (leaf 38924746820)))) (.fork (.fork (leaf 39058980934) (.fork (leaf 39730249820) (leaf 40133034092))) (.fork (leaf 40267268206) (.fork (leaf 40401535092) (leaf 5046837))))) (.fork (.fork (.fork (leaf 5128809) (leaf 5210739)) (.fork (leaf 5292669) (.fork (leaf 5374599) (leaf 44834103871)))) (.fork (.fork (leaf 5554845) (.fork (leaf 5636775) (leaf 5718705))) (.fork (leaf 46981849669) (.fork (leaf 47653020231) (leaf 47787254343))))))) (.fork (.fork (.fork (.fork (.fork (leaf 5898951) (leaf 5915337)) (.fork (leaf 5980881) (.fork (leaf 5997267) (leaf 6062811)))) (.fork (.fork (leaf 6079197) (.fork (leaf 6144741) (leaf 6161127))) (.fork (leaf 6226671) (.fork (leaf 51143107153) (leaf 6243057))))) (.fork (.fork (.fork (leaf 51277341265) (leaf 6308601)) (.fork (leaf 6324987) (.fork (leaf 6341373) (leaf 6390531)))) (.fork (.fork (leaf 6406917) (.fork (leaf 6423303) (leaf 53156618839))) (.fork (leaf 6488847) (.fork (leaf 53290852951) (leaf 6505233)))))) (.fork (.fork (.fork (.fork (leaf 53962023513) (leaf 6513241)) (.fork (leaf 6595163) (.fork (leaf 97) (leaf 469803011)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 11545476112387) (leaf 37933755179011))) (.fork (leaf 77524764762243) (.fork (leaf 8246941245443) (leaf 12644987756547))))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 91818818592899)) (.fork (leaf 22541129293831) (.fork (leaf 22541129293829) (leaf 79791760605869319544422404)))) (.fork (.fork (leaf 95118293049477) (.fork (leaf 112711552835717) (leaf 46731190509573))) (.fork (leaf 83417800140907063963435012) (.fork (leaf 117110136348821) (leaf 122108149311589196837830788))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122109330011296305306026116) (leaf 84022336846697872777953286)) (.fork (leaf 118209782210711) (.fork (leaf 13745439023113) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 1812094987) (.fork (leaf 14698373275) (leaf 51131384569883))) (.fork (leaf 121506572230805) (.fork (leaf 124806046703747) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 125905692565637)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 128104447385737) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 25841409253391) (.fork (leaf 33538661834773) (leaf 93091568025198314593337380))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 65425170161687)))))) (.fork (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 35737953558581) (leaf 66524816023607)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 66524816023593) (leaf 106115288719541))) (.fork (leaf 106115288703145) (.fork (leaf 134200063987519584241811612) (leaf 96114251522628260181950494))))) (.fork (.fork (.fork (leaf 140200686117023) (leaf 4362477601)) (.fork (leaf 17248559295) (.fork (leaf 17248559293) (leaf 54430859288579)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 117111747289221) (leaf 127008023060679))) (.fork (leaf 118210990497927) (.fork (leaf 128106595147913) (leaf 128107668906181))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128107668906121) (leaf 130306960629963)) (.fork (leaf 1695823) (.fork (leaf 61028197556239) (leaf 131406606491851)))) (.fork (.fork (leaf 140848787191138354948751506) (.fork (leaf 64327672045651) (leaf 141453323896930263275028676))) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263274913940) (leaf 65427317907539))))) (.fork (.fork (.fork (leaf 65426781003799) (leaf 135804116164759)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 66526426882133) (leaf 66526426882073)))) (.fork (.fork (leaf 66526426865737) (.fork (leaf 66526426767385) (leaf 123709622509769))) (.fork (leaf 123709622493385) (.fork (leaf 142662397276985583665217688) (leaf 68725718556749)))))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 123710025212121)) (.fork (leaf 7181459491) (.fork (leaf 6644326435) (leaf 15504023779)))) (.fork (.fork (leaf 15369789635) (.fork (leaf 64328209031237) (leaf 130307766132963))) (.fork (leaf 56631493189671) (.fork (leaf 131407277777123) (leaf 135805324288227))))) (.fork (.fork (.fork (leaf 131407143526567) (leaf 66528037642281)) (.fork (leaf 130307497500845) (.fork (leaf 62129856946281) (leaf 70926084186217)))) (.fork (.fork (leaf 111225898279995991999184976) (.fork (leaf 68727597867061) (leaf 66528305913909))) (.fork (leaf 139104664330421) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 66528440279127)) (.fork (leaf 66528440148023) (.fork (leaf 140204310323383) (leaf 151729562424653919393988822)))) (.fork (.fork (leaf 66528440393833) (.fork (leaf 66528306077753) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))))) (.fork (.fork (.fork (leaf 4227337) (leaf 4227349)) (.fork (leaf 4260119) (.fork (leaf 4292893) (leaf 4342045)))) (.fork (.fork (leaf 4325663) (.fork (leaf 4292907) (leaf 4358443))) (.fork (leaf 4292909) (.fork (leaf 4358445) (leaf 4309295)))))) (.fork (.fork (.fork (.fork (leaf 4243763) (leaf 4276531)) (.fork (leaf 4358453) (.fork (leaf 4260151) (leaf 4358455)))) (.fork (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4342091))) (.fork (leaf 4227405) (.fork (leaf 4342093) (leaf 4325715))))) (.fork (.fork (.fork (leaf 4276565) (leaf 4342101)) (.fork (leaf 4342103) (.fork (leaf 4309347) (leaf 4276581)))) (.fork (.fork (leaf 4260207) (.fork (leaf 4309361) (leaf 4325753))) (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4358525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473221) (leaf 4473223)) (.fork (leaf 4424093) (.fork (leaf 4407711) (leaf 4506027)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4489661) (leaf 4473299))) (.fork (leaf 4424149) (.fork (leaf 4473301) (leaf 4424153))))) (.fork (.fork (.fork (leaf 4473317) (leaf 4473319)) (.fork (leaf 4473333) (.fork (leaf 4456951) (leaf 4473335)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 11677319187))) (.fork (leaf 12080021523) (.fork (leaf 16643981331) (leaf 16644202616)))))) (.fork (.fork (.fork (.fork (leaf 98966247473176) (leaf 136349643374616)) (.fork (leaf 14362001443) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 11677491246) (.fork (leaf 136351119769646) (leaf 13087703092))) (.fork (leaf 12080472116) (.fork (leaf 136351522422836) (leaf 16643981371))))) (.fork (.fork (.fork (leaf 16644530296) (.fork (leaf 942147) (leaf 16643981379))) (.fork (leaf 16644595832) (.fork (leaf 136352864600136) (leaf 136353804124246)))) (.fork (.fork (leaf 16644792440) (.fork (leaf 136354475212896) (leaf 16643981419))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 23, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 23, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.holeEC 1 (by decide)), ⟨(sz.holeEC 6 (by decide)), (sz.holeEC 9 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 10 (by decide)), ⟨(sz.holeEC 15 (by decide)), (sz.holeEC 18 (by decide))⟩⟩, ⟨(sz.holeEC 19 (by decide)), ⟨(sz.holeEC 20 (by decide)), (sz.scStep1C 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 2 0 (by decide)), (sz.scPropC 3 0 (by decide))⟩, ⟨(sz.scPropC 4 0 (by decide)), ⟨(sz.scPropC 5 0 (by decide)), (sz.scIncC 6 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 7 1 (by decide)), ⟨(sz.scPropC 8 1 (by decide)), (sz.scPropC 9 1 (by decide))⟩⟩, ⟨(sz.scIncC 9 2 (by decide)), ⟨(sz.scIncC 10 2 (by decide)), (sz.scIncC 10 3 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.scPropC 11 2 (by decide)), (sz.scPropC 11 3 (by decide))⟩, ⟨(sz.scPropC 12 2 (by decide)), ⟨(sz.scPropC 12 3 (by decide)), (sz.scPropC 13 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 13 3 (by decide)), ⟨(sz.scPropC 14 2 (by decide)), (sz.scPropC 14 3 (by decide))⟩⟩, ⟨(sz.scPropC 15 2 (by decide)), ⟨(sz.scIncC 15 3 (by decide)), (sz.scPropC 15 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 15 4 (by decide)), (sz.scPropC 16 2 (by decide))⟩, ⟨(sz.scPropC 16 3 (by decide)), ⟨(sz.scPropC 16 4 (by decide)), (sz.scPropC 17 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 17 3 (by decide)), ⟨(sz.scPropC 17 4 (by decide)), (sz.scIncC 18 3 (by decide))⟩⟩, ⟨(sz.scPropC 18 3 (by decide)), ⟨(sz.scIncC 18 4 (by decide)), (sz.scPropC 18 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scIncC 19 4 (by decide)), (sz.scCapC 19 (by decide))⟩, ⟨(sz.scCapC 20 (by decide)), ⟨extraU1, (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 13 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 49 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 61 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x33b013b411da00ec1f6d83db01db436da0b6c036dc3ad81ada056d04b600b6c3cd81cda066c1a6de0a6c026d0e36831b011b6086c006d0fd683eb01eb70dd605d680eb43b581b5b02d604d6806b07ab7c1d580d5a1aad05560156c3958195a04ad04560056e1f2c0f2d039686cb02cb6032c1d2d06960296f04960096878b41c580c5b0d160516808b43858185b810b020b4005a1fcc0fcd81f306f341798079bf0ee606e6817341398039b0f66076681b343598159b80b307334199a04cc08cd803307d341e980e9bc3698169a034d0ea606a6c0a98129a014d0f260726e064c1a4d05268093071360c4c044d04260026f87e303e340f1a1b8c0b8d80e3076341b1a058c098dc03183d1a0e8d03460d46c1518051a1c8c0c8de048c088d004687c303c36070c1b0d058680c307437068602868243402183c1b07060306868302837f01060e06830340818101b00060ffa83fd40fe837eb82fd00fd43bea0df405f5867d027d403e83debc1de80dea1af5057a017ac39e819ea04f5047a007ae1f740f7503ba86dd02dd603741d7506ba02baf825d005d43cea0e740675869d029d404ea1c740c75c08e810ea00750fda07dac0f68376a0bb403b5e1db40db502da826d006d61eb40eb5035a86ad02ad7015a0e5a832d40968116b005a0f9a83cd01cd7e1b340b35019a874d034d605340935009a878d038d7031a0d1a828d40468386b061a021a820d000d787f503f540faa1bd40bd580f5077541baa05d409d5c03a83daa0ed5036a0d6ac15a805aa1cd40cd5f026a046a803543ea81eab03aa0daa82d5406a83aab83550155412aa01541e5583950195434a814abc04a838aa0c55022a042ac00a83f2a0f9503ca0dcae0b9403950eca836501656099401950f4a074aff034a0d4a82a540528392b064a024a8225401283e2b83c501c54362a0b1403158745034540a28122bc02283c2a0e15030a0d0ac1428042a1c15060a020ae081400150ff283f901f961be40be501f20ef2f83790179413ca01e41ee583b901b9435ca0ae402e5c39c819ca04e504720072c3ec81eca07641b65e0b6403650eb2835901596096401650f328399019970d3205328099438c818cb02320432801907e97e0fa407a50dd282e900e961da40da502d28269006970f52075281a943548154b01520e528329012978229002943e4a0f24072586c902c94064a1d240d25c0a48124a01250f120712c0c48344a0a240225f0e120612810941048004b0fe207e281f143788178b80f1077141b8a05c409c5807107b141d880d8bc3588158a02c50e620662c0988118a00c50fa207a2e07441b4505a280d1075160d44054504a200a2fe1e440e45032286910291602441c45062281110211700220fc283e140f08370b05c201c2876103617816102614030a1e840e8581a106a14150a02841c85c1908090a088500420f82c1e080e0a1b040b05f01820e82834140a08120b00820f02838140c08340b828100814380a0c0404058201000143ff01ff3c0ff037f20bf901fc0efcc1bf00bf219f904fc00fce1ef80ef9037c86be02be602f81cf9067c027cfc11f001f21f7907bc03bcc36f016f203790ebc06bce0578097900bc879e039e606781a79053c013cf0e3c063c811e410f000f30fdc07dc81ee43770177380ee076e41b7205b809b9806e07ae41d700d73e1ab80ab9015c872e032e604b808b9005c87ce03ce7039c0d9c82ce406703a73069c029c824e004e7878e038e40c721a380a39808e070e4187204380839c00703fb20fd903ec0decc17b007b21dd80dd9ff02ec04ec807643db01db3036c0d6c82b6405b039b383360136411b200d81f5983d601d6436b016b3c06b03ab20d5902ac04acc02b03cb20e59032c0d2ce0a5802590e2c831601166085800590fcc07ccf81e606e64173203981d99836601664133201981e99c1d300d321a99054c014cc3930193204980899e00981f19078c81c606c660b1803190e8c834601467048c008c878641c300c330d0c050c808607067e0c180419040c800607fa60fe807e90df482fa00fa70ef406f4817a413d003d30f74077481ba06ba782ba00ba439d20ce804e9823a003a43ed20f680769c36d016d203690eb406b4c0ad012d201681e69f07340334869a414d004d30e340634811a410d000d387ea03ea40f521ba80ba980ea076a41b500b53c135003521ea907540354c3550155202a90e540654e04a808a9005487ca03ca607281b2905940194fe1d280d290294824a004a61e280e290314868a028a701140e14830a40850105300140fe483f201f2786f202f2407921dc80dc981720272403921ec80ec9c0d9035920ac901640e64c1990099208c800c9f0fa407a481d243690169301a40ea4835240a9012938052079241c9206481a4982920092438901893c0890109200490fc407c4c0f1037120b8901c40ec4e0d88058904c4806207a260e8806890d440544fc051039120c8902440444c01103e120f0903840d84e0b0803090e84834201426090801090f040704f03040d048282404103813060402048202400103fe383fc01fc437e20bf003f1877c037c40be013e3e01f01ef1077881bc06bc60af002f10e78833c013c70478007887dc41ee00ee30db805b880dc075c7835c015c412e201701e71839c019c434e20a700271c38e018e2047104380038c3f601f6207b01bb1fe0bb003b10ed8836c016c609b001b10f5883ac01ac70d58055880ac43960196302580458802c07cc783cc01cc436620b300331874c034c40a6209300131c3c601c6206310d180518c046038620c300431f0418001887f441fa00fa30de805e880f443ba01ba381740274403a21ed00ed181b406b4415a005a3c39a019a204d104680068c3ea01ea207510da805a8e03501d5106a881540254601501e5107280328fc34a014a202510e280628c08a010a200510fc807c8e07901b9105c880e4076460d90059104c800c8f0f48074881a443520152301480e488324409201123802407c441e2207101b1182c400c443a201a23e05100911008887840384606101a110508808407047060802088204400203fc307f003f086f802f8780f8077841bc205e009e1807807b841dc206e01ae1c15c005c21ce106700270c11c001c21f600f61fc0ec036c20b6101b00eb0c1ac00ac2096100b00f30e0e6006610d308298009861c600c6102300430f00300fd083e840f40374305d001d0876841b400b438268006843d420ea006a186a802a8405403943e0ca004a10450802807c860f2007210d9082c800c870e90069081484124002430f10071081880688782880088438420c2004218208000843f820fc007c1c3780178203c10ee006e0c0b80138201c01ec1f83b001b0435820ac002c1873003304098208c000c1c3e801e8207410da005a0c06803a820d400541e094001410f208390019061a400a41012087100310702200420801043f001f0303c00dc082e000e07c3b001b02058104c000c0c3d001d0206810d400540e02801c81064081200220600801f0107800380f0d80058080c043a001a0302800480804043c001c03818006804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17dd16048c144161217091ea4827c43de231c91fa485d4c12b60d5b0ff98302c3eb61edb16a84c72610020d0106788b4225d9309db0fed8376c10760e2705738a50245933051058485c2410e22d09057885bc4104620c99ca48fd2618263c4905a989d2613a60a330bc98236c18160a5a9ea4cd22440912d498b9882bac18160d8a9ca4c20042ea624490bad85b042e1629089b24c2a8c11a209cd0598825346502098a9e24c256c3fe61f5b1818491262ea60d7d06ad8302c15352049840087c2413a6176910c482e942f4a179505d587eac3fe60e0b0bf98292c3d0209710b844862610021f09182889944161217090f408230410e22d090b948fc22691308010f84824441a2209890bb48fc261c62098b05c587fcc1c161f5b05ad8c0c42ea53d098b8587e6a5a131f0917e8836224a130df51df08238a5213094b0b844c42615ca0e289084c274c41423e6105194d8263fe60d9a9304c256c2eb61ff30b858352c12962bf09604c20043e120a81055885ac43d1209770fbb8aac25fe31ff306a5893424fe330d117688afc649a2170899f8c20043d820ac10b848a0442e6125f18ff98256c2d5a175298f8c3264124121f1841d87f1a7de30e350f404bbc63de226f09b78c5e4c16a526f184f885e4a75e31ff304254abc612b622909978c2004194216a105fc4b3c6114217f89a78c374c12f61f7b06ed824ec13ce1ee71e00832cc163a0e729db8c5ecc3d592b718fb2828ca66e309d306a587d2c3fe6170b04ad82b6c2ea609b30519485c678020cd49f38c7d6c63a12e718f8482054162a0d89056487eca64e30ca31dd88f1c615ba09d305a985d4c12061ff90f95822ac3fe60c0b1a588236c7aa13bb184e98256c16b61ff3070587d6c2f3625b186b18e6c614460a3294d8c274c2fe60a0b0ff98382c12b634b1066d88d42556321d106844cac63e5217949158c29c479631e8106788362269630add06cd8256c1ac60c0305a9482c615ba09d31e988358c18060b5305198256c46631ff30fad4f4c613a6223106cd4d4c62e5208049298c7a042de22931843883622626309d305058382c19b60a329b18c7d2c4c630a330b8582b6a546317091918c212c44631ff312c84f0c618962c3186058222a68630b090b84829c473a20d889818cb64413a5203186058236c14652fd1856e8274c1a96174b0fa587fcc1c16170b04ad87c6c15b623909ce8c33c453a309710f404c74614260a3290e8cc14419462ed184e98212c1496094b0ff98382c2e161f5b0bcd85d6c66a124d18f84835a41cd20d889868c274c1a961f4b0ff985c2c1b36095b056d8cd461ac623518ba98f5462d660a3296a8c7c2413a60cc90564828cc182632e090a8c29c42e113e51840085d8415c21e809328c2b7413a617f3050582c2c3fe60e0b0b858256c19b6089b11c84c14615ba09d304258252c3fe6170b058d87d6c2eb623918b9e85d4c5b230c1305194d64613a625918fad828ca732316dd193087a8c442121918b6e823f479212e918400825843ec21e809d48c392c1a16176a9948c5cf445230e130ba94f24615fa0e729648c7a443d0134918b6e85ce416060a389448c200414160a2b10d087a025e230e1d04e44dc4614e20d889388c2b641a493b118be68cc4256230b1b0b9e4cc46684225211b908b44613161f8b0ff985c2c16361f5b0fcd89a827c231ff3058d4b8461ac623e105ad498462ed21ee116088c846502217089108c7c0c3ee53c1187058292a582317690f7085f34166138118f5187dca50230a4b1808c382c1715201186e985e8c54c12fe1866e82c747bc127e184fa8ef862f360e0b05b54cf8618ba0c6891f0c382c2f353de1842e832ca5bc3088906e982dec188e0d270573883842e9208dd04348297419aa0a7306594cb862f861fb29170c30042dba0dd50bea85c7419ba21610fc64c38614ba0cb29070c349c15ce3c01066e4dd863e1216c90f6487eca56c317e50b928271246c309e10bf0835025ac308010f84824441a22093094b0c274c614208e290b0cfa84198d3e618f8d8382c19b536619f50823ea4cc308e71d30c376c1c4d2a61843985c8a64c3085d0f5182b3278c309d306e987c8c159a386185198217415660cb29030c2b7413a617f3129087fcc2d861ec312804ce8615ba173d063a8aa042e3535a184008b0043e1139a1840083584590131a18bb28272243430b9904ec4fa862fb609269750c376c13b60d409350c2b7413a62ca10f61882844d020a329650c2b7413a60b630fb185b0c61430cf305194828615ba09d30f618b7026e4308010f848c8843d020d5106b082cc45a820b6906c44948615ba09d30bf98282c16161ff3070585c2c1b360cdb044d8af0264431f090470895045a820d889a10c2b7413a60d4b0ba587d2c3fe60e0b0b858366c3e360adb15e0c28cc19e626810fb18b7061946173c9ae0c7c243ffe0a6f06c44a70618ba174898e0cf9041c7121c185ce823727d8308dd066e8db0618ba171d0ba44eb06111208e9057485d224583097b05bd8376c10760d6704538a3067c821ed29860c7c241b120add04b785cf419461f6305ca8cd063d22173091a0c7c24770209d296a0c25a42ea20b3092a0c2da42d22173094a0cf00411b93141859887c5472013e418b6e85d0c12860bbc9320c20043e120add04e98ae043d020d5106b082cc412d20b6905ca8238c3ec60ac3065185cf47703083306c44ae0610021f09056e824441a220cd704eb834c42e7a0b95065187d8a7d031f0904e987a2414652681867985f0c11c52a818605839aa65031ff30b7548a0611c2093506fa4b20611c21e809a40c302c173524818b9e8e2063d022881844d85c2c161520818fe182a327e030a2d1780c2eec16f60d27045887cc4111208dd066e87ea4185217489280c366c16c539018b8282fe252031f5906a04c40615ba0c05065185cf410460d789300c7c1418f13a01840087c243ffe17ef16004f00648020dd29600ca0043d013401870585d2a48031ef306f9832ca50030a0b070585d2c1b11) (ReplayFast.packedGroup 6 0x2f15071a85ed4710134d5840087c2415ba1769112a87fcc1316084b04b58366c5822173106fa827d419420ac10f408d684161617290fa885c2c1612089b04ca8bc54146a1f6305018ce8244ab1f09056e85fcc1a960b1b0fad836247c4a399505c587e2c47ca0e0b0b8582dac3f360df504fa87d8c6b2b097d050185cf2732b08010f848b0442e6209510b9487a04158208c106fa8ea441c11229599888839466292c95859885cc45a820d510f488d682612b098b11f287fcc76f12f15856e837d413ea0a35158ac2ed42e793315856e85e0c1306173c968ac20041636089b0ff985c2c13160b0b059885cc41aa22c90930ac388c2f221731073c8d5941b153c1584a883622582b1f09058d87c6c11361ff3070585c2c1096174b05858362449a23e510b788382247cb098b0fc587fcc2e161f5b0fcd8a58253cb0c01047382b9c1bb6083b06438279c3fb628a506a085dc419893ce58449839ca59cb0c010b6e8206418320a389472c25ac61cb1ff306a54839616361f1b044d87fcc1c16170b04c585d2c161637209eb2c2f142e892d65980885cc26acb0c0b059549596131617309cb2c34c43fe6098a98b2c5b741ba60c530729832cc177a0ae71532c20ec114d326586008359c16ce0ddb0bed8276c150e0d410bb88f69240cb0ddb064385d125f4b0b2d05b64de961cf60b8706128289412a61ff091d2c7e0c2e793da58f4c833125b4b083b1e524d696128608d90b698359c1bb60c7b04c3892925d4b0e230bc88b5243d193aa5841d82b9a554b1fed04074ca9615ce0cb31e52c349c6d092ca5873d82e1c494b1ff106924e29618a60cb29452c30042dba0dd30f4c85df419fa0d410669839cc3fb60c53041d8b49615ce0cb29a92c30042dba0819050c82d12624b0c350f40484963ea60d249f12cc28413a52e258fad8336c3fe60e0b04158a24412320dd89e12c376c13f52c2586ac82812684b16f106c4490961bea3a910b844a0961a160e4a9812c27c412e235a09fe2c36d43d012fc58f8487d6c15b61ff30b858232c3e960d891268829c4139125c5841d82d1a738b2fe1046e4a7161ba61ed30b69831cc5d8b0d7306594db163fe60e0b0fad85e6c658b0a3305118238a798b0a9905de4b31612760ca69a62c5b6416ea0a609c62c7a4c12460e729862c222416f60afb19f085d226e8b0cd513a2c385419653b4586e9838a43eba0de51ef04f5163d460cb296a2c7a64156a092092a2c7c7419653945844485b44182a17490572833525c8b1f0905b4825a41b113a4586ed8261a548b0c9917504c916163a0cb29122cfe1410013c45840082b7413a61f2b058d85cf441420dc31fc2cb3c410092f85856e8274c2d861ec306b14ae1616320dd899c2c36741ad92385845382ef27b0b0e7505de4b6164fc208e29ac2c5ce469221f4305de4a6162ed2248498c2c3374430b266106594fa161a860bbc9742c7e742e913685842e823724d0b088906e9828541c2a1749065987dec12761ee69242c200415ba3705070082c042fba0a3d1a2c4dc1615ba09d314fc8bfe4640a3af90f618370c13ba1fdd06b18f4e41b36179b0ff98382c14960b090b84821c46bb13205840087c241a220b11066b828041a023c291a2c8328c5c223c7097fcc20043e120add04e985b0c75f20d110588828041a023c2919388d16253f30801056e85b541202170105ee830f44ed13af98f84887441612170910bc821c418e208c906648f0a47a720ca315bc8e4a43fe609d31dbcc7d6c73612b799a588358c3fe60b9b0bcd8302c1c160bcb144887c6464f1217984e98fae4537224791274828cc14262ed8993cc2c6c41423c7986bc8358c68f334810595491e610021f09056e87d9466e220b118988362463920af10b7887a043d8220c9108485cf41ac63609058d4a6e61b7209d312748e6c27d732d39165c893a445721ff31aec85f0c6b2122b984e98256c46a12cb9840082b7413a60bb31ac887fcc12b61753073e8842412e23d3914d88f1c446731f210f404f4e671b23668969cc20043e120add101c8cdc41b120cf1057885bc458721ff30bf98d7643d021edd0f6088b22587309d304ad8d2c416a6175304d989d22407309d31274828cc5db20c131aec87fcc175634b10bca820545a1135d98f848352c3e560b1b06c488284102a3530976cc5d4c12b60d5b05ad87fcc18160e0b06a587b6c3f562e710bca4e36610020add04e982c042e0231590b6187b0c1ac60d9b0bcd87fcc1c160c5b052582d6c16122ef105a94c56615ba173d10e882c6c2e360b090ff98302c13e21ef104ad8296c6de13459840082b74653216d511cc8200415ba0881066b85cf443a20b1b12f885c2247330801056e8d9a417d217e905a78b06413a60a71130485c242ea6084b0ff98f9c255331fb305194ca6610021f09056e89da41bd20be90bf48345c169e2c19150c88c643fe6084b069585c2411922600918cc274c3eb60a33050985d4c14e22608948cc321c150e0ddb0bed825ec11ce08471d60885c254331f0904e98332411ca2a30960cc7c2447d2175304ad85d6c3fe6170b06a587cac12960d890584820542e520bf891f4c274c14262ce9058a888c43e1209d3042582c24146608db056d8302c2e1608ab0fa582fe42e520d889674c274c146624e98f8487d6c15b61ff30b8582eac3e9623a89bb4c20541b112769840082b7413a62e6906408335c2e7a0b1b0f8d87fcc1c16095b066d8c7442ea52e699c348d9a610020add04e987a042fe626510ff985b0c3d860d9b06b14e1a610020add04e982754103e2aa919d48284c4462392895d4c5d942f2933a985098b6a247530d89040a85e525b531f0904e9828cc3eb60adb0ff985c2c1096095b0fa582c245a520b529554c7c2413a6175304ad8356c16b626090ff98302c1c160d4b0fad85fac3f560a7106c4820542f2a0a331db88274a5a530d89057885bc44e91392984258854252531f090bcd87e6c1c16170b052587e2c2e1208c90b984c8a6100220610f404f0a615ba1edd04ee8377417ba)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x801056e837d413ea2281056085cf42e620a030fc58f4243ec52a0386e88281264070add04e98228c146626810b9e4900e2dba0dd306f182f8c15a520039bfe828ca7ffb3e410b9c4bff6107617669bfec308c11c527fd8b6a87b5415e92bfd86d18241267fb1f09126885c2416120a7106c485bc444fa179f05cf8f8927dfb0add05c187a0c2e7926fd99de87f5a75fb16f1159e4abf610ba0da3066648bf61bca17489e7ec2b7413a60a330fad8336c3fe60e0b04ad87c6c50ba0b529bbec7c2449a217950bf2820541b0a0d890638821126afb0c010b9c82ce41842290098bec80c41155217d8f848274c3f4a0d849b3ec7c243ffe0d9d059485aa42f29227d8f84834a465612c7d86b6834b41b59247d8fff87aa412da1e9c983ec23042f59207d856e8252c5da2170b060185d6c16a52bbd916683762677b08010f8482ac42d6209089adec25942f2925bd8411839e2737b0801056e8240c2d8a173d058d85c6c3fe60c0b042587f2c1cb20b2105844b2f61ba608e70bf38d8f2717b083b1b9e4a2f646c20c00985ec374c188e0ae7121e833526e7b1f0705c382e1414492b3d86b283622667b0b2b1f7648cf63e960d889e9ec32a449b92d3d84718d1e414f1253d8ff98262c1661293d8b6e82fec114e35849f1ec274c2d4625b09b1ec7dcc1965263d84bd87dec1bb6093b071387b9c68792c3d86058312a687b39c506e9490f613ca0cb29c1ec2b9c4a8a20e0981ec28a419a9203d85958d20411c52fdd8b72832ca6fbb0c15066a49f76181609aa9deec30043f4217a1068248f766c6209d29eeec28743f652ddd840a8d77613a6175105fc87cac11561ff306058366c11b632c4936ec274c1a961f4b0ff985c2c1b360adb19624d3761cca3d5c926ec7c2413a60a23051987d6c15b61ff30b85834ac3e960d8906c885d9418f13d5d8f848366c17361ff306058352c16560d8906c8898025cbb09d306198335c12ee2f850bcd8c1741c1608e1071a8917616d60df49c2ec25941089285d860185cf260bb080106cd85e6c3f361ff3070585c2c2fe60d4b05b587e2c76392d9d8fad8336c3fe60e0b04b58282c6e39219d86cd85e6c3fe60e0b0bf982dac6e392a9d972282cc2653b0dd306238349c19aa0a730fae492761a420d409c4ec2c6c11361ff30b85825ac1616371d9cd08eb524e3b17b504fa4ec763d0239a11722827d419420b30968ec5b74121a0d030f864e4762ea20d88948eca6c44ca1311d8bed837ea423b08010f8485fcc1a96261d9e0a87a02743b094705a385d1c1bb6083b051d85c9c11ce0d270fb38d532603b17cd0b7748076180208890b6e85d2412f60b7b06ed820ec2f760c870fed8350410320a191a9285d142d261f709f76c288c14f12eed840087a046b4223cd0bf94abb6100217f30f40821643de22a2c9a76c8db413160d8b0fc587fcc1816170b13e682cac3f361e911dba82a5412f1236d8b988364459292d6d866d8f8926adb084f04618c5b272db093b06538f90262db0c010b6e820641832084f069c87fb454db09fb05fd85fec78db0ddb041d828ec11ce0d27107087d9c6a59206d86c485d441c612fad8bf98282c3fe60e0b05d58336c475b2ead0bca4f6b615ba09d30fde831f42ec60aa30519832342f6620809756cadc413a536ad84c585e2c3fe60d0b0fad821ac7c4a17949656c208c562134ad84058302c3f9538ad8b5185f0c1ac530ad8b6e838ec4a5a093b05a18390c194e0bbc9596c2f345d49332d8b7c8346414f13d2d8ff98352c1b11352d94e2823724a5b09db0fed8bb241bb6083b06b382b9c538a20e09316c25ec1bb609469516c2aac1b5609850f624f0b613a617f3050587fcc1c160bab0ba58336c49a23e2510fa4df3616161e8093e6ca13410013bcd858d8dbd43fe6392891e6c7fcc1b22256496e6cd35475aa0d9116b282daa539b0d9106c44c73618160cca90e6c30042dba0e53046982ef43d320cc50510827f2459b17091412838aa599b0e5313884d3362dba177507298340c19a530cd8b6e8f90419320d39046c82ef415263d6506694cd36196608d906298b9325a9b0a9306694d5362dba1fed066e82374538a214d872182d0c17792e4d86698d93615260bbc9326c7a8c17793a4d860085b741ba60819060c828642e8a0a251c26c224c7149284d8bf98f1143d01204d9bc6827627f1b1f99068c85cf26f1b0801056e85e644342173d15c287a027b1b16dd06e98276c3fb60e3b06ed820ec12760e2706b38279c15ce0ca70fae82174196608931c628334c491b0e5305de4e2363e120b1b0b8d87c6c6dea1ff306058382c2e2a098b042587b2c2e960d890b7885d441c120e310f5487ec415220a9d1f5a4d8366fea3af110064e8363e5a1fb29506c7d741c4e0ddb04dd85b1c11ce0bd11e304e0362e7a20a1062c83012401b0b090b8485bc4604937f58f848274c1a961f5b06c4893447c4a16f1040a82c2473eb0a4b070587eac43eb2b710bca4fbd615ba0d8311d24dbd63e120b1b0f8d87fcc1c16084b0ba58b9d259eb089b0b9e4d3d67ca22881198a4e3d613a60b1b0f8d87fcc1c160d9b066d8e6c452c13b75856e8274c2d861ec30bb14f5d612e20e3512124d5d615ba33151f12837d413ea08e304be8ac525ceb0d89126885bc416113a7585de823641a713275840087c2415ba16d50f6a827542f2e0ab70b5785fdc2dde09ef0bb487b842dea096b05b587fcc1c160d4b0ff582e2c1b120b310b78886d615520a6c9f5ac7d746cc20e289b5ac2a142f9d26b5840087c2458221731129a87fcc17d60a1b1e1a8ecd43d0235a1040585ca415520c0b040d839b2766b09f10bda8254412da2341040d8302c169525358f848352c3fd60d890b9482aa41cd92e3584258d8d67c223314931acf0d43d0209f10bda82d4467093c35840087ffc13220ac10460824742f593035856e87ffc13e217b505a882c241b3a099506b687d8c18060b9296eaceb543f5d35d5866b8255c5ac2098b05c587fcc1c160b1b05b58cc545e293ad58400837d413ea) (ReplayFast.packedGroup 6 0x246b98d58b9141a96174b0ff98382c12d60d9b0f8d8a44a77570b951f1287d6c19b61ff307058262c141639a105984a6ae106a0df498d5c892c166121ab9b558faae626217c316514daae7ca224aa9355c25ac16d632830ff98382c16361f5b0bcd8c80a4957080106fa827d4126a3fc49055cb28c184631309795c2fb47c82240a9395c20047ca234529595c26d44901332b84da85cf246573e130ba44f4ae10021f090fff8220419020e1104888344416220989060b82c5c132e1f9705ab87d5c15ae0dd70f82880aa48573e4116054e0ae2f3a0d15042987dca40572d8b1da58ef2c172a2c531f124ef2e47963dcb0ff68295a479739cb1ee5c385c58221ee10b768892a73970a5705f982694559624e3070b4bb2e2dba38730fa187bf43e192acb84c587e2c3fe6170b058d87d6c3f3626a1044b82a1469260c2d041d8b7845de63e729da5c30041cc22b8b17c58992c14ae0be10408835043fb6083b05738f004185a09a518564992e649616ed070b4a92e18460a329925cb5844497098b05c587e2c47ca1ff3070585c2c16360b6b0fcd8d18a5f173e250fad87fcc13162d6095c5c7db43fda09ed1aea8295a5b170a6906988262c3fe61f5b1f128fa2a431727530b694fa2e13a60a330fb28ef4c1446203c9545c8f4c743a363317804f22e4e660cdc9645c359c748a0c249245c7c2415ba09d30b9e8380c13b2082b051587fcc1c161f5b0fd5828cc174a17a50bca4d42e11c61f63041188282521708dd042e831747c173e730ba44b82e173a08dd07138349c1bb6083b047385d9c581716d31a05cffcc3da5240b8b698efcc3da5280b841d8349c15ce343c9ff9c5b741ba60853052988d4a77e716dd06e98324c3e263df385de87e4c196535f384f88a7424be7176919a04e7ce43e628bd0516894b243e73493041d8fc025de73a1d16d2898ca4de70c0b04054ebce71e622f3066a4cbce11e23ab29179c22241ba60de505148c61249e72661066e4e3ce1ba61f8705238376c127608e70593832cc3e3a0cdc95b9c394c1249337390a982ce246e7089b1b7a85c2c6ae70b0b1f28495ce16b2175913294a5ce175a1709161e85faa7ce7383d06e94b9ce1c762cc505de499ce182a0c249d39c376c1acd2a7384e28e6f46ec522738f5c85fe278e70aa304688301268e71ee11f59491ce2f22168c9c39c30042dba1fdb05fd82d1c114e0bbd168e8350c2e1a0d750641835041c420d389ad9c7f6c5d92083b05bd82b9c766620e09f59c7f5c756632b304ca8e4ca75670e090f4a834226567084b05258392c3fe60e0b068582c6c2f36176b1489482ce16f60d270573883844e6708dd1d99c22247fa60dd29999c35d41a812333966987b4a7a671fff06ce829b26a670bbd065a8350272670b951f1287d6c75e226fc9f19c23742e3a2e849b19c20ec4c6708a70bb38bb4a5467088906e985c9c114e0ddb041d8389c16f60ae71070823747fa7171d058e8c3842e9127d3966985c3277a70a2304bc4af4e177a0cb51a7148f4e180230ad06f08874a6ba708010bf987a0412e2091915de4874e3fc20d409f69c854440192ed38b6e8b34c43c61ed30b8687c343e060afd05de4b34e429a16dc9a69c200416c20ce10f404a34e1002089b1de685c2c16c20ce11be649d4e2dba0dd307298314c46a70bbd0b89832ca5aa71f0905d7836dc14ae0d8894a9c5da45d220b0890a9c30042dba08d90fac8994e60260bbc9d29c5b7419320a99174982ef278a70dfd05de4b14e72ca1f5a9a29c9c743d0124538f848274c146608db056d8302c2e161ecb0fa58c20a77270a7505b64ae4e1b821f0b044587fcc18160d4b06c58fa4a73270c0b0f454a64e11260cc498c9c32cc11261f449f49cb9142e612e938600830ec2ff60d41066c82ce265270add049e8b974193d2c938501835b269270bfb045389c4a71270cd51449c7e1c188e0ddb041d85c9c17f627138bb38ec4e2dba3e411c7185b4c1672088305de4d44e2e260b430f694e44e1a460e729489cd18c11c53113845a8350242271f431f424f84e1ba60d2705738c3842eb93a138fb18ca0c67863bc3182e4f04e1ca20c689609c20ec188e0ae71ba24e04e3e3a0c2d10704c04e2d320d409009cf90416713fe38b6e8276c1c760ddb049d8359c194e32e291f1c5b7413b60e3b06ed824ec1ace0ca710a685b4a43c7176713718390c2da536e385a8839324dc716dd045385d9c65c70bbd0b6982df415a52ce386ed85c9a69c7097506a04938e2ed20d309c71c5b747ffa3e410b7e87b4a7ec71ee10bb4838226ec717250f6249d8e15ba09d3123185b0c3d863d6385b18366c2f361f9b0ff98382c2e1617f306a582dac3f1608011cd0837d45c8a305d056085cc258c739b104e94d18e41061f629231c200415ba23230f6e828d441460df5057a85c8410462ca30f4085d043e823ea30fad87fcc1a560d9b047182a541af13ea39f128238c1b360b9b0ff98302c15360d7d04898d642594717f3050587fcc1c160d9b16b68238a4147096b05b587fcc1c161f5b0bcd8f894510608e29191c2b74448638230b9e82c6c3e36089b0ff98382c2e16098b04b585d2c16162b8304008e6841bea0e350f408328455393823840082b747b860a030fda8ca0c67861e811de1c38d473420df499e1c5fcc6d060a0a9ee1c200415ba09d310a1827d412d60d6b05b58ca0c3fe60c0b07058300c114617f306a5837ac3fd6091b0fad85fac17160a330b59836cc5c8a0b310b988cd0c1c6a307c99a1c20043e121fff108e87a04191208c90f908367458f9214384e98e68414160e0b066d8e6c274870cdb07058282c73412243856e8ce0c7c4a1f5b066d87fcc1c16096b06cd8282c3e360b630b9e8280c570739a104fa4ce0e15ba08e306cd87fcc2fe60b1b0b9e8e68410022d85128487ed47de136838ff98382c1b360cdb1c414ca0e12d60b6b0ff98382c3eb6179b1c41cf8943ec52883965682b7261071ea906c44820e15ba0df51aca827d26e071e910b988262c17161ff3070582c6c16d6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b5784498334a56af080704838a19a46af0bbd046c8adca5aaf08d905de4d55e15320a9304624e55e4322092305264c55e3d9a26ab1e734f95e19160a8b1b2bc7fcc1816084b05a589e9a64af2a6505bd4895e15060bbc9e2bc22242e3a1fc91da24915e172a3e250fad8336c3fe60e0b0425820ac1416261a9dcbc230c134a16d299cbc31842e1923978b9382ef27b2f0d9b0bcd87fcc1c160d4b052589e9a632f0a750fa64865e3fda27d29f4bcb34c59b52e9784d28e24a6d2f097113048ca5a752f09c9070e828ca652f175307098284c79fa27f09a4bc2c6c3e361ff307058212c2e962bf09f8bc5d9c64752f178444833744c7a2d869d8bc5d242e3a3108998bc20043e122be70b8482c2414e230171ae987a046b421ff3058587ca410560bab06cd85c2c2f2a0dd9044d85ee43eca0d1912458358a602f08010f8482a8419e209d906c48c39410552be7840082b7410960e4b0ff98342c2fe60b1b071587a041bb23f8d04ec4bb9e2f6617ac9b73c7f6c17f608a71ffe8f9045ed60b389e73c7b341b6a09f49a73c9934196524e78400825e419820a789873c5fcc14161ff307058212c2e9627a69db3c27b443812b67840087c24172a3e250fad8336c15b61ff3070585c2c10960a0b0fa58d0c26ccf3a610fae4999e6cd60b089d33cea943fb52a67866d82b6c3fe60e0b0b858212c14161f4b1eb54a19e11720a049833c7dec4c7a093b0f738f0026f4f3769040249e9e49a23ed29dd3c22241ba60b7b06938eb04103a0c1d06ae4969e180239a78f8685c34116a34e290d3c230c18021fdb05fd82d1c1672170d0f868318462253ca78ff985fcc5d2134a784448374c664e081d060e89c9c7d8e0b5d05aa8f09a4e4f08d506aa8f09c1ab93327969383554638e3ac09693c5b74504e2027041d8350c3e8623849093c2e7477253e27858d87d6c64053627841d8a09a4c4f0e2d16134e89e10762a27869382b9c7802343c9e13cb26c1a4d2c279ad98d09e504e083b05a38b01a504f0ae714e34c09e5ce60d409013cc2ec6b663c01047382b9c1bb6083b04a38229c59b53dc784a382d1c1bb6083b04738a71e780220b298e3c25ec7f760b7a9f63c22241ba6081d060e8393c14be095f0bae838b41c4e0d2706ed820ec13b6172705a38ab6a7e8f0bf305078cc1a6e8f0add105087be414fa25bc99a3cb18c11c5234786168be1a7a8f08ab06558302c2e1608eb04f5822346dc52147856e8262c17161f8b168887fcc1c16170b0fb585bac3eb61e9b0fcd822344a363e250bb187ff46f0d2f8786878d61a6f0f0823052149e1e13b61fdb06ed820ec1c4e0b7b1f604b61e6d8208dc9ac3c7fdc5d0d25878b6387b1c1bb617db07138339c68792e879943820dc3dee091713038eb02650f08370f7b8245c76f52c87984a8274a690f08d11b2482cc4510f088d1fb58262a410f16dd045385d9c43c62cd307298d9343da5330784448d01c15d208e90ffb820dc17ee0d0f0b8787bdc122e174907168981e12f60b7b06ed820ec128e1fdb1603c229c55b53407841b8245c500d3807940588eea500f0c010b6e8d7ec1baa0bd506d78387c163e0e2d105988fee10760b4716fdc230c1c1935fb8b878dbea4bf7090706838376c2fb60e2706bd8339c791536fb86878bdea4df70cdb056d8382c2e160a0b0fa58cdea59f71f09047182ee410f21fb91e9e85e5241f7173119bd82cc25ef70bf70f7b830b476f72a3316698d1ea66f708010f84836443d22261c9abdc20043e121f1b044d8382c2e16174b0585836244cf725410f404e9ee3d222eec953dc7ffc1c1d327b8b9882cc41b221e91108e4d1ee5bb630ba923dc2d5470f71f551e008239c15ce3fbb86ed820ec128e249a93ddc222416f60d271f198337247770b4713194f6ee100209d3051987d6c3fe6098b151d85cc416621e810fdc82ee412a224dc955dc2224743a2633041d82dec1a4e08dd0bce87e747c1530bb87168a8cc416635b3041d82d1c59b53b3b86e987b4c2da61f1317624f4ee13b61fdb071d8ff8c1bb6083b049d8359c15ce0ca71a054d8ee1966203b1a8982ef25477098b12f94c8ee1a3a24f317954f0ee134a389b04ed8376c12ce0d6704c987b4a40770dd304f985bcc196537db841d8878a4fb70cdd10b08293257b72ffd0b694cf6e2dda0ced0b8f4f76e4fba0c4a96edcd6cc713535db8f848274c14661f5b056d87fcc2e16098b0fa58a7342e613adb85e087dc255b716dd1c4d8844c59b53cdb8689828ca59b70c010b6e87c342e1a1f35045a8836e66660bbc9fadc22243fb62ec9041d8317416f6271b1c0985d227ab7083b0fed8e26a6ab716ef04168e56e54663e41132d4c56e3e121ec90464826b25cb7088905bd88caa4cb72a331059820ec2ece16d30f6988e6c2dda1f090b7a82dac2ed60e0b068582e2c1c9617310b84823244b36327491cdc5b743e4a0b2f1acdc394c6c99259b8b6e8294c177a0d71054982cba7d37266113a94ba6e4a3608d1129e85baa75371f230bb14aa6e185a331b1c4d8ec6c5937083b1a4dc2d1c49372ecb149e4e26e61360c00944dc388c48e5309b85f0820441a813f1b8ff985a6a5e37089906728e06a4e3732a506e94ec6e1a4e36851a8d4cc6e3fb62ec9041d821746a373e7316f04946e11a20aa307264a46e10021f09059885cc413220b91130e4986e69a609d9110d837626437092d15454886e10020b090b8482a842d821e809c0dc3564182a0cd50fc38311c1bb6083b0b9382fec63812beb8f848238c47ca0d9b14948b5047a5925eb84bd82dec3ef60ddb041d824ec1ace08a70f738bcaa75d7096b05b587fcc1c1617f306a582c6c1716179b18608990261d7311d0543483ae190a34729fb5c7fcc3ed52f6b8600895cc2db9276b85ce85db276d7088906e98219418ca0cd49eb5c2c244ad617089ab5c35644ce5256b840087c2418e20e711e58485ae64d60b089f35c214c2f3a0b6c9b35c20043e1209f112984a9ae52621e809935c200458d61f089e35c32843d012c6b8b848f5d44561) (ReplayFast.packedGroup 6 0x80b0b4f8302c103623bb04618e8745576083b0b8685e7c1a4e16b5063682a7411b9590194379c404684e169eb880ca8cc7c8225d7170585e7afc030add04e9960042d861ec3050f8243c190a176932009c80498020c9eb900c5f3416c6179b182e8382c67e2245cb600ce26c69354c0194379d006743a389b1d0f590061cc21ee116938327ab00327bf0ffb832146dfe0b951f1287d6c19b61ff307058262c12d60a0b123f897fc101e30ad1c4d8e1fa4bff08010be68eeac2e620df504fa8bbfe15823c6a9b7fc91fc70fe286f1c4d8203c2f9a3b111235827dc546625fb072882a147c822a6d1d0987c8c4cfe397f0bf982c2c59461ff30b85825ac113620829cbfc200418021e8105a0835041b420c150682499fe18020d2106a085f041ab20e389e3fca8cc799e347a9a3fcb9145235247f87308e1fe6fbe083b11dd8d24c101e0a851d88827da4f7f3abf073087b8472de23ef135f82d1a5b7f0c010fed82fec168e08a7176583504799e3397069c4dafe477626bf841d8df7a757f1f051aef4aafe75e61748995fc7c241b12169112a0838c4139a0ad09c5fc200416361f1b044d8d25c3fe60e0b0b858262c1096174b058582c243d021f0906788dd7c1b11293f856e8d8fc1296207d0b858b35a6c7f1f09056e85c2416120a710678836241a961ff304ad8abc416a6173d06018c3427fbf083b10434bf7e12ca377c9befc222416f60d2714854af7e114e1767146048f7e13a617650fc88ea5a6bbf176911af4977e48ae36df07258342c1c560dd9048c8af9a6dbf08010b8482c2449be17f30ff9820ac1bb216c1198b4937e1002261b05158382c1716375f04b88eaba6ebf08010f848232410e22339071848d7e180216dd1b4f8e5bc1baa0bd51b2f85f343dde2dfb12e28ec6a6cbf3b9f0ff985fcc1a961f5b1f128a09c10760b4716fd8fe7c3ddd285f85258382c1716327a9fcfccacc42d52f9f84e98a46c549623e49dcfc20043e12098b042585cc41662170905848232411821f210b948d6827d3f0a9304498f7ca6d3f2e1f1f8f8a8cc6b662827041d82d1c5dde209e9a4fc366c3f361ff30b8587e2c64f5209f956d89bba7e3f0c010b6e8ec445a3e0dd505ea87bbc18723dc707064b47e54662827041d85d9c7c3d291f84e6823445a220b309f0fc30e45cdd2e1f96778e7bc76222a1e9d0fcd89c4c652a1f8b6e8374c54662827041d82d1c2ece23ef131985cbc7c8216d30f6982a4c11260bbd178b87e4c430923ef860085b741baa0bd5048687bba73df2a331413820ec168e36ef1777c2a14179d36ef931989bbe150a3e410be785f345b9a2e0b0fe74b3be61de3e25147782a1464dd28ef8fbc883ba61df2a670fad483be180216dd19378ec4472de0dd505ea87bbc121a3d6f84618251c168e3c6d0ba34e5be504e083b045385d9c7c822e6f8b6987b4c4cdf3e9b178b4e9be3e1a21cf0b864c9be179e2c6f169385f3a58df17cd19598d35416e217089437c38ec72da252c9037c30042dba0819060c82864146e098f0fa785b3c17021f810f9e822f4190a32af1b578d5b4150a3b1104474dabe59ca362705fd4eabe602e1e809557c368c1c0932af9a578230c715e085514574d2be14223627055d4e2be54da0e389457c30e42d0a0a8504478ec44109e2f1712c38a09c1c4e0927041d8376c2fb60b870bb38319c11ce16bb0fd38ee5c3da6262f90088a8ba745f2e8f1ade4a8be11120dd30bd18de94184a0c5305c485ea417520cb305d182944163a0acd0bfa89f6a779f2d1111b64af3e150a260e99e7c7c342e1a25cf071087bf441b525cf86008bb3c12720c6106a04873e18022ccf0b6e4bb3e2dba3ccf0f8685c3412720cb51167c320c17793ccf908985b72599f0e7515e94d33e180216dd10cb8b34c1cea09751a9987c325e9f0a531e9d4dd3e1b36179b1da7c7fcc1c1617f3058d828ac69a6204c9aa7c200413ea096b06b587fcc181617f30ff585fac12da08091527c27c47de20bac9127c276c3fb60e3b06ed820ec12760d6705738329c7c82248e97c7c37345355378f84f682c3c771f25d70bcf4ae3e14f224e70f8c48e3e2e2a08a50b9285fe4448a09589cc7c218c44e5298f860085b7415320c9918134ba3e17561fab0ff98382c2fe60d4b05258f5aa791f1fdb05fd8229c4a1d248f8b6989d4c3da5288f8be083312611f16dd06e9832cc1126089d06698e55c49192b0f8fb98334c3d46364c9e87c222419d21f690ba44943e16722f6b0b9c4a43e15660a329887c7f6c17f608a710098854c7ff9260f860a8b092741f0d210f404a83e49ee083b062382b9c63ee200f0ba182a646aae30eb0b9c4803e2dba0bbd0b9387c9c1bb617db06438361c4bee0e25066a85b9462c925f786e987e541c2a319298fbc374c11b20e5304a182494130e0ddb04fd8359c1c720cd30449825146e8924f78b6e85a1c170e08a71aab88d5a7eef080106008b5dc1a820d210fac87a04124a097119794b5de10020b41146b87a0413e23ab298bbc20043e1209d306cd82e6c3fe60c0b0bf98352c3eb62fb70665836241466080904f8838743d021f9104e44bede3e1209d306a587d6c1b120a3305388288c726e0d629adbc5b741ba61f5306298394c69e20cb3049182ef26d6f0c0104d0836841a492ab786e98acdc516e0a250629832cc2dca29191d264a2de1ba61f95070a8285419661ff104498819418f52b378492830943ea608d30fca838e461d617449c9bc5e6c78223ab2989bc26841a8121378b858228c59e92e3793c3822226c6f09d906ec886842f322bd6991bc27d44956332a9e1bc200415ba1ecd13558c55c43562b2b04fa480de19b625b09febc5c7478ae0e289bebc5b742e4e09a7112b4af5e10020add048c8346449012dd78b728a64a6baf0a9d07364975e100230e71d6b87a0413e217b504b687fac6cae081a9d6bc25c41c6a0bad14b98bfc417d52cd78bad8ca4269af0971071a826b271af08151e164a35e3f620d7105578326411892f57860a828926eaf0c4b13abcc7341391)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc0b0bf98352c199617eb070d900c411ce1ee706ed824ec1c4e1f7b2c1885d2412520c5d11a087d741b220a713c18c2874139158318f8487d242e3a0d890fae85bc46bad403186e99ef44a7a2097b1adb8376c19a61f8704498dd12f7a316dd06e987e542dca334d26a854f46180216dd32e8935441b4208d906a09d746177a0a9329a0597461002088906e987ffc1c2a0a15065985d2411261f4929a082474142234d71d075db4616f60c47069382b9c46da5ad18f84822241ba6098b06c587fcc18160d4b0b6585facfea20cd5070a8285419661749058e87d243eba0d89129a98346153a40d18b7887aa2fea3088906e985b9415ca0cb30ba48217412521f5d11a08287414e20dacb9a8c30541ab24d51041d82dec75822f1b2aa853546114e71511887555461ba60c0705838311c15ce08b93fd083352e2a30c010b6e82aec17f60b87071c85f0415320a1105de8394c6d6d4651acc8820ec114e17671f2087b4c2da67c511d60899baf8a31f7b049d87b9c4ea54c51af8899e42e8a3349f19a38b21c16627851937d85cc2b0a30ddb04fd838e290a33adb06005c1462dba0dd307298314c177a582106595be46b7223314a7c8c20ecef23088905bd98842cf235b91198a9ee462dda7b80adc8c2c6c3e36089b0ff98382c2e16098b0ba582c2c41f56d9199bd85cc29b23088906e98ee9cd3225a40a2c8c373c105e59919dd38a09ad323081d066e526461c5a0a9eb8c8dc0449d222e910bf987fcc13160d9b23f053a4615ba7011071185e44693e17630b9882ff413160d8b0b9e87fcc18160a7d2f70824ac3ed61f5b0575898547b5a1f38bc48c5b741ba60de305f187f8c16661733041694c44be230895054a826547c4a36ad066d82b6c1c16170b050587d2c5d2220faa988d98443eda0bf30ff6827b43d3e1f9f0f709ee04ca231683198a8334c1636089b06b382d9c3fe6170b06ed85f6c10960b0b04ed8261c150e3f76b308c222417e60ad306b385d9c1bb6083b04bd988461a4e3ba71f605f04641562e9133e05b04616361f1b044d87fcc1c16170b04c585d2c16162e91148d5c0461a560b2b0ff98302c2fe60d8b17488c9ea9fc31f3505de5df8670f66640abf0c336c97c223aca3f0c388c2f2217631ba3834c297c31f0904e982c54102a0d89051983644144659e1069882be41bf209791a3c85d8ab3c30d8b0fc58302c2e160b2b0fcd8ef4c2df21762af70c2b743f7a0a7d06bc5db8610022d4105988d7041aa2267aad70c7f344b4d6ae190ce8b6747c4a3346a970c225476e962e1860085e8410c21f4cae70c2a146dcd6ce18fff8357c2ebe0a77114a830ba89c30c8d144d5e3863ffe175f1030830ba91c3080b050582c2c18160e0b0b8587bac19d6089b3db08946c145e0e2f198a5ed8615ba09d304e18223296c3081b137987fac10361ff306058262c16964d619cd08b91441f55561a4308cc5416361f1b044d87fcc1c16170b04c585d2c161639a11a3f5798619ae09d71e95539863e1a170d059c85ce418c20e2106a0569862f921748b530c5b7413b60e3b11f18376c1276094706538b34c3e1a170d0f9a87c0c1779446186ed828ec2e4e17471f4b52186d94220ab1cd054186152231f0b030ce3d46a15406184768303aff432aaf17ee57e862ece16d2b7d0c30b46fbe3f5b041d82d1c114e34cebdd0dcc848b422e913cd052e8666e61738b9d0c2fec114e293d1e678cdcafb430a9d0f545768617e665a0b6d0c20046d2e1e811c5f8a4facb4317d12810516869b820adcbcd0c200415ba291f059882d443ea2357b295087fcc1b361f6319018228c11b60adb0b9e8302c2e163eab0f4587d2cb94152a1840085fcc2d160d4b2e50ccafc3d016ca190559c284172a3e250fad82b6c3fe6170b04c587d2c523570a184e999f045c8a0d4b0fa587fcc2e160d9b056d8800aae430b951f1287d6c19b61ff307058282cba41732184c587e2c3fe6170b0fcd91702ba43098b04b59e8829a430801056e8352c1696174b0fa587fcc18160e0b0b85825ac1b360e6b0f8d82b6c13ea4fc11aba87d8c14060ca1063a5e8861bea682104fa5a8862eca391ca510c282c59460e0b066d8b18a84430add04e985b0c3d8609771eb15d08611ca2f10aa10c375417aa442196fd87bbaf0430bbd2c10c2c7472ad6821840085cc45dfe0b30a810c2a94df81602185d58f29cf3817fc1971b8e26abf830e2d16935bf06105a4ec0a7e0cc8dc15b977c19f1288cc4773d67c184e9882acfb821ff304c58366c523608e30fa58308c4c617dc186a587d6c5f3d6dc186168213a9b830b0b19e18faac426d65c197a788f8a8b833e270fb15e70617561fab043587fcc1c160d0b0bf98292c2f165ec185849f3042e114ec1903791b04868156c1845385d9c466546c18f8485cdc3d5e096f0fb782a242d120df706429d302f98308010b9882cc411822338ba60da504175e17cd0f708a8cc504e083b0bb38f9043da616d30b6e91d04139e0a85072983564177a16fd1c5751d062dba095307298b754177a17bd1d7554d0618020bc1144750d0610021f0938a082ac42d6216b704bb87ddc3fae494106db9a506615a4180a4a0c5f3441d57141b04085a543d2a0995362082c3c3fee3c7f040785f344ec56641ad209190610761fdb360056906188e0d2710708237411120dd31a8d8b7842ee6303cb620c7c94fd024441068f9a604195d4441860085b74ff020dd505ea8287cf7021eef1eb78b7eaff03778126008327c2f9a3292bbc0dee0450de740134c085cbaf70308010f8485f3448d63b1111258cacc69aa173106448950411923c371fb187c843d020ad11cc98202ad3032a3314138f904a303083b0bb39a2028303389b2f405fa061cc24280af40c8eec743a08c30f8685c3410760d2705738838411ba29c506b38376c2e4e21cea140c7b8499021eef1eb788fba990337df041d8dafc114e17670b978f904d1031ed30b699c2061526508184498c592c1030add04e99f80415c616e30f718347c161e590107308ba443dc2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2aaf06e888bf4196546198f848222413a60dd30fff8c43c10760b7b057d82b9c102e79e904ca87c94115e0ae50b7285d2419660929072e8314c3ee61f2336f48ba4462ee0d630511828cc3eb60adb0ff985c2c1316084b0fa58362414e20d910704838c411e23c12b6f4c274c2fe60a0b0ff98382c1b362036bcf4d07a461ce1f6104b08e35c6b420a713574507a65d2243891b068212c18960a7106c899ba63fe60c0b06659d0846b216ae984e985fcc141630e70ff98382c3ec2096105188232c19b635a13274dd084146544e985d58f29c5d1d58e997489db82d1d317692474d7c4494422e913a28583a611121ee5185e85d241b460e5d062987dcaaed34b6905ca85f34be217b69a51091d22b6d34d2112355ada63dc27b80a5b4c7ffc1c1e53698bb4955a2c6d309d30bca828cc14460d63199688282ead308f10634555a63dc27b90b2b4c2f342ed27c10bcb4c5b74799e1f0d0b8682ce43e6a22ceb0b4d29a4407609a535309b1a411863b970f6989d4c2e4e0ddb04a396b82d4d3384d0f69529a611ce0ae706ed820ec128e1fdb04538fa5ad8d30d67223087d9ae8d3088904d487fc2c8d3786905fb984a2f0d3088906e9924a4c2520da504328319416de0cef05f98230c134a6a6111dd820ec1a4e40a90baa82a144b4e0cdd22c885d1c143a1769051d87d9c3da608133a54932a49d522e910bf98282c12161ff307058342c3d560bab0ba585aacd9514ea99db3821bc19da30e721c48212c18960a4b0ff98302c1c160d4b0555826ac3f566ca997ef938a2995309632f885d2a6b6523b670437833b461ce43891b068312c14e2176506c889d5a8153402904a385d1c3e8e0ddb051d824ec2e4e1f670ffd8ec4ab6531f09174b83374150a0a1d22c88ba44944217f30505828c43fe60e0b046585d2c71ae0d8905388c68292530b250f928230c9c516129bf1485d54694d7e29b7148fb1c5a4d6e298faa8d29a9c53542923148809c17e63ec6a314c30041a5e0bf335308e69ce45316dd04a385d1c1bb60a3b0b9387d9c3da674299acd85b4aa85308d50baa9a984805209470fa38376c127617270ffd92e8280530c013e6487c342e1a0ddb045a827ec1a820c61059c5ef261ba61fff0f99822cc16be4dc9046a835542eaa3ba7041d8869a9b930bf332e45d72617563b4f0fd559726118669c8a2e4c3294f393176923645672619da28d2b4e4cb8dcf5925ae0b8e4c7bb47dfa0b1b044d87fcc2e16084b05858ba442e1209711c5f51b2615e674c8bd64d3e44168d5ac985ae823541ab94ac9b1648389ae593738926648b49ac5930ddb04ed8e26af99309db0b938ab6ad99309cd3dd0533262eaa3326ba64c7bb4be9154c986ed8231ac9930d1d0b9a87e32f1930b9d18cb563262d9a2a26b464ceb04ee920b7ab864c38b4cc8150c986e98b04cae9140c9856e87b7471595f49948e8ba44db414f4985739dd26107657498fed8e26ce74147499cd09d142f693080113fe82b72d69309d304b58db1416d553498548838c2c69339b10bb150d263fae16ed2ed08b8d47ec54d4987138349c1bb6083b0b938239c2ece242ab4a4c2b742e7a0a431f8d82c6ac2930b1b0f8d8226c3fe60e0b0b858262c2e960b0b262451926662a3e1104c556926a5c234ecb524db044e3214a49ba248327ae4930baf0f70837dac4930e150fb950926190a2c10be24c226c2e1635731a4b53126db222c10ba24c5bb4121d5449945e87a14762544499513820ec168e08a71e6785c343e1a0e7527f050126150a0d5913078241c1a0e0ddb0bed827ec3e4e3ccf059c56e2610763ba71bef52e264b8a5990b9c4cb76c11aa3d5b1dd350e261002176914a98d7cc2e114d89864285da4bd8155899c4d9be82cb1359891d6051626118665c11c4d5662612f60b7b0fbd8376c1076093b06b38229c3dce2c0ab744c2c8c2f194e898fed9ce82ed130add2484838f419861f4f05b78287c18be09dd0fee82fcc134a16ed211085a0c8e120a2f3f848edd4112a09951dcf87fcc2fe60d4b13e68dc8412e23210bf84c366c3f361ff30b8585fcc1a961f8b1b9051c26182a0d59228482e7cc61209951a4f8edd2c6133b9f30108f65c3fe63b7506a587d6c152a285f19fe5142613da09532cc89b5c471794909856e8274c98a20ae30b7187b8c13c616cf06778347c1cbe0cdf041e82f4c17e61ed904d2959c42dda597106579b02494e277b0b604c5b748fe20c55072a82ba47582291904bd82dec1bb6083b0bdd87f6c114e310f24288f904e2a277f190a982364cfe3364d066251fc611120dd326b885e7c4bae17153bd887ad46a9e16832178820ec16f60c0705838311c15ce72f10717830541ab22f1b066a822e42dca0ae5130783814196617490f6882ea412e67af184d183494531e585104c35cbc611a22e9b14438b04285e30801060087f6c17f6310f33b8935441c720c15070c85f041c5e48e106a092d84690e0d2104b685a743d023a7b0404838d4572567718400830041b320da106ac835041c5e48e105a082a8c78e63d470f405b5c6a3025990a6b8c27b44f7609531519820ec7c825fa0acb8c7c941ae23b9f1d6b85c244c221ff306258847418160d6504d582112ace30bed12f5966447582083b15198fc5a94e31f090fff82a141c5e236d046882a8c690e098b0ff985f2c3e560dab0fb585bac12367b61072687ad41b6a099d040a822a478e62b6104ac5dec6100246510fb6827b46f1e179f0b8a832543e4a0caf3a5882a141c5e4b6111b68262c1b160b8b0ff98302c1c1617f306a585b2c123617eb070d8292c16d676b105388a93c1c1176b18f8487ffc1b12091d129a85bc469ae1ead123e823d44e5562b18fa4829c490a20e090662823c4424974b1b7988f9042e4e08a706ed820ec3f0e0e2705bd82b9c75825ad10b98836444d696f318b6e9cd441c5e5531062a839547582097b05bd87dec1bb6083b049d8359c114e4d510f738d6dc11b22e4caa98c2224eda2083b0fed82aec2d0e08a70bb38c43c96c2236d04c58362c3fe6) (ReplayFast.packedGroup 6 0x82d248451e96775639a13c2856e9611120dd306728226419aa50c9060a82854197217490bbc82de42f925ea5043983314799e2ce30643526961c0a1f23126e8d3742ec541a58bb889272fd4b6a4932b457a9611120dd3044c82de42ef217c9043983314190e0a8706ed85f6c13b60dfb1c4d8d5f2f94b71c93ce4572961ba61fff285282fcc13e616f3073b8353c1cde085f044f93d24196550a584448374c3ffe7c25073b8353c1cde085f04578227ca3f257491c4d8230c17c2083b04ed82f6c1c76224f05bd82b9c102e0ddb0bed824ec1bda0d67053d8361c194e76250fca82b942dca174906599dee41cba79f8bb12c274c521e66258b6e8374ca1920cb3062a9d1a418a60cd3069282a4c5aad7c25b7e282cdc151e1f2f069785cbc3fda44259c4d8230c13b61fdb071d8376c1076093b06b382b9c194e248eb7e2de5143e3e0bb7042785ebcaa8a0bed04f685c7c1ba677b911b69d144131616830ff98352c2d961f5b0416993143f2a0ae50b7299b141966085d3cfc85f9c3fce081706ed85f6c10760d670f939ef42cd8b16dd047382b9c1bb6083b0bdd8321c1ace08a726a89214411b20bbd05498d55c178a0cd2b262c2224968a5b45047387b9c1bb6093b0fc38389c3ef63ac1066a828542e921f490b8e8b54c3eba1751306856d161ba667f9065952d161c2a085d3cfc85f9c3fce0ddb0bed87e1c1af63ac1066a55516e8a2168304169b5c2f28b0c010b6e8374c3fda6a45040c830641b1e0e4f0461838e413f617fb06ed828ec11ce1f67353485b4ad48b2087041d87aec158e0d27057382f9cb88b0c0104448230c10220be1391482ae4105a558526c8826c41b620bb104a485e2414a24f85072a8a89a9f0b638512fb82d143e8a35570bec8224c184a316504c38e9cc772d6385864382a1c1bb617db0b9382d9ce0a216d2aac2c3004111216dd06e98219414ca0cb706a09f3241c7623e306ed824ec1ca60c8706538a63c6c9a1744a342c300411121fff062083524169208d7072b85a5c17e61fed1043820ec15ce08173bdc88db413161ff3041687d6c544e09d306e983154de0a5f059487832cade0b085d3cfc53c1618020889056e85b7413a60dd30fff9dde416be0e7706a7839bc3fde085f04578227c621e08c3041d82dec2df60c0707038311c158e086705738205c1972203b337c9c044ef72606128fc977e4cff20cb3070a8314cf3f20a33066982dcc14460a93100885d8c17fa6949072e97b842e920a910572943243f9a0bc90626829341a9a08b53bfc823643eb23026bbfcc2ce4784a37d6b3fcca43c13a547f98b6e85ce413f60dfb06ed85f6c2e4e16a705de87cd413f95df986b387d9c1bb60a3b0b9385fec74a63ffcbcfcc274c18a60a330fb98288c753551f98fad8336c15b61ff3070585c2c13160a0b0fa5963a2cdf308890b6e8374c19ca089905bc85de42e7209fb06fd85fec1bb617db051d85c9c150e1f67207c831541b921ee906d482c8c19660c531587503e6111250c9066a8b75c142a5a60bbbcd2ee43e3e0a9f05db8213c3dde17af0b978c43c17e6083b05bd8311c1a4e0ae705f38205c7582088904e98374ce022082d3bdc98184e8f20cd5050a838542e920cb30fa487c7415663ce50fae82f0c153a17631084828ccbdc21f5b137d87fcc48a6098b060488db2e8f3088904e98374c3f2a0ae50b7285d2419660929052e8314c3eba1f73050e87c8ccf726348bbdcc366c794e349eb3dcc7c2415b62fc50b858364446794bb98600822242dba40b9103085a0cbd720e4104a0826c41b620bb10724825242eee0b3705f987fb4541e7229041683954d4715eb98b6e95ae4157a16bd22ec55ae6a97246b8b35cd3664146546b985f987fb4f9720d8f167282fec10760d2736e093642f9737f39072a82ba411d2082d339c552e6180216dd06ea82f541b5e0bf30ff682c34168e083b3b9c502e65d224738bf9ccd24c5126083b1db59dce61a4e0c2d26c859ce611865438a39cc3004111216dd168a88db4e02274511a4f8262c1b1616830ff98302c19160d4b0b6587d6c3db66bd9046a8395415d208e90416950e41c82094104d882ec41c9209490bbb82cdc3fda7229351cc7c342e1a1f35073a82ef42e4e0ddb06438359c3e8a50811dcb550e62dba5839055e85af4f3b15839860096b64bfb27bd9072782e043f02201d054757f66180216dd06ea82f5417de0d0d13168eb02f7b31fed3530902a2d7b316dd21ac977643d7a09bd0beb82bdcf1215dd98b6e96764157a16bd0f6b85ddc8bb349913cecc7fb4f79159d9860082224edb20c4105208352416920bf30ff6838b4744e3492bb6cd6b64c5b20c77072782fbce5b15ad9865b8363c1b5e72d9871687fb4c8d162d985f987c2413a664d906c483644bdc220a131a45936610020add04e9824a42ea20a33051185d8c41420c2d053e821f4bdc20a790fd987a4419f20a1d0f408348419e21ea90f5082a742d6a2a0ca1acc7c24111209d30fff82d7c3ebe08d7073b8353c1cde1fef042f822bc9d12083b05bd82b9c4076465906c4824a42e920ae51487943228cb30d912f70882842ec60a231edd5c9661112404906ac82ea416720d251d22827ea98b31fff34cc85b3412c661690fb6837b41b3e60590bca9de64de31605985d587eac3fe60e0b0bf98292cb33177998f848274c102a75992ccc8212c18961ff306058352c3eb60ccb06c4828cc14e24d9986c89d082eb3330e7357487d8412c20a711ad0566665d224388b4ccd4a64cd321ff305d59ca645d220a0b070585d2c19b63e252b4cd2f842f2966998bf98352c3eb658e91f1292f846d59729984c588db2a5331fff06179738410760b7b060382c1c15ce0ab9258c592663ffe5769044f9a3a42d9a1769384cc7ffcc2d21f6d06f68367c8c326f1986179738410760b7b060382c1c15ce0817307492c6611727e18b98cc2b745d22295315b38f65c10960a4b0ff98382c3fd6091b04cd87d6c3f5617950ff28f8f46cfa2fb706c98b24afc33088906e9835648092))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80127c6825b2ff1b321b0b4f95fd4161d4f8d84f88c4942de9578d840082b74eb1a798d056a85b543daa178f0f829c3242dde301d0bfb85da43dc2355abac6c27a42d1e0b8f154d98dd2f31b1f0534c6566363e9e5bf4b4c6c30042dba5df52f068375417aa17d506de87e5c2d6e0a1f254685b34b482083b05a385f3488414a8dab8697684d91a16ed0f77830b447f65a40b646d52343dde0e2d17c355236452a082d05e7897ec5e2e306712c38389c124e0ddb0bed8201c11ce0cc734ba822e4cee9570d8b41820b4b482083b05a3838343dde3315058d87c6c11361ff3070585c2c1316174b05858222473422e45059885cc41ca2306712c382a443e9a22e114e057836180216dd2c728206418320b1704169e8363dee620d04278e2bc2d06520d8b7697682c41b08c31c575083618a60e15051257036122a2a02b606deda44dba2e44ba06d67247de9540d867690e22c81b1f79278283984b949580d8b9882cc45a82099105c8835446b41400d855182344428e0b30b7fac5b747d3e0dd2bbfac265456cd57f58b769c7d2cfeb082d04a98af6cb4815bf5b33a828bad7eb26671a4b52fd615da0b9f0bdb85da4b2ea082d3b44577d63e1209d30f4b85cdc131e1eaf04b782a242fa6777530fa82ebae3eb5da10b418e7cac3eb17d10be69c92410020df70bb485bb4bb4248f50bc18cc543e4a0b1b044d824bc3fe6170b04c582fac1436085b0585909242e620b131e1a87a041aa24ce504e7523d6bb423315058d8226c3fe6170b04c58212c16165ec0bbbad1094df415775954d85a7aceeb088906ac830544c1e2aaf06e88aafae6eb26670b8454dd63dc24908b1badfb543f1d437584298f9ac2da63a7305e3535d610021f093e2482c2415e21ef11535565d6190a5560b4bac374c82ea0da3065982c74dd1141758444823342e9a0dd11d9985d2418a21f8cb33ac2694f4e946759e1285ce2f4eb1fff2bda829a418aa547506af85d7c3eae0a77064285f341c1e1ee134ea551d62dd23ac10474835ec16f617db041d8361c3e0e08a72e708f904ae295fb584f696622df6b77c11dcf8d8d4f70157b5840087c242fa243d505f9956d41a220cd704eb98ed62f9a5e61198a82c6c3fe6098b21248385aab6b7ab504bb832142f9a4a49048787b842ed24eb52f5a827b4c6120b9eaf5ad5ad43f5a6308a75ac2654ef723b74ab5ac2e7ccd6b4d4904168ed9af56b0add04e99a4d415c616e30f7187ddcb96a16ed0587572d6161e1ee1239a8de3cbb42168306ac8305488aa70b504a98ee3ae16b16d306b387d9c1bb60a3b0b838261c2ff62f57071c83114170947358f9293394195d5b35a22a9a99415ca16e5041d82dec180e0b07057385d2411720cb313078381418a61ed105d49ebc2d26b08010f849d8d4156216b1271a9f8d63fae3f63171a9d1929c6b16ed0feb5d8d63e0a6a34ab1adf12414e22372a31ac274c54e640c905195a8d62f9a53d52e1a87db4105a2f1726a490182b86b50351cd085fcc14160b0b0ff98382c2e160d9b066d8226c7c4a57a4a81ad5f54172a2e450ba58382c14161f1b198a96da2afab47d537c8976828fab09ed06079be44ae422d9d10ce8cd1aa7ab1ee10bb49314287ab1fff06af85d7c3eae0a77064285f343ffe0e0f0f7085da4d3ab6149198a97c4496d151d5ab9092da2c3ab0ab904cc507563e4a3d6abf6ac200415ba1fff04f4837a417d217e90ff48345c2e2e0c37071b87a3c171e0a4f04a782d3c2e9e0ccf056782fccefca168304d287c14ca2a60d4b46ac7f6c517a5ce0b86ac7f6c517a310eb06ac5f442f9a6f550bb485bdadeab4b150f87922548eaa75e534aa51d56132a6b55060a91152d6ab1f95044485bdc3e4a0c8f06ac83394d4ca0ae5041d82dec180e0b070ba4822e4125249a4b4aac22241ab20c150b7b99e543eda445507329a394191e0ce5353282b9410760b7b060382c1c2e9208b904948983c1c0a34dd072887c8c49ba0b310bb1822546d59445586008335470361f8706238376c107609db0b838261cb9c26a6505c285f04626e356ab3cac3004449e7995066a8ba5c70361f87062385f041bb6083b06a085c1c130e6a652b8a85fc48b2b0b851ab55e6561cca16ed34728323cd4ca083b05bd82b9c102e088906e992994191e16e505728b96c19661749050e824a4cf7224dd1eae8f89414f21763069582cac3e461ff306058e0ac1a960c4b0bd58cff2912b0c551d60823a41af60b7b0bed820ec1b0e1f072e7095c5618026a6506ac82e14184a09a11bd252c56ea2a0c953af285bdc105a461504b287db4dae20c8eba8adff94ebca7e14b28ac2a143e1e17cd3af285bdc2ed216ed230a83254ffca7e15b30a8262c1b161ff306058ccf46b216615b20a87c228c2b1f093e0a8a8643eca359111ee87fcc1b12098b16a05f0563e127fe53c0a8d6443fe6098b320ac5cc45a8229ccbc0ac33cc7dda0d2b059587fcc18161f5b0bd595a62ffcb0d4b11ee87fcc1a563eecbbf2c7c14e3ca0895054a82654172a3e251b5687d6c15b61ff30b858212c3e9617cd2af29d7963dc216f6aaf2c2cc42dee1f090b7682c242e1217291b885c796beca09a50be6963943eda16f72b7287b842ed248e4ab72c7b842fa21769297287c3cacca0c9533328b4f2a5cb5ce525329b39285cb2f1b22729cd42b9cb1f253672c323c99cb735106ac830545e3644e59f208a994aaa158e584168e5bad1cb0d71293252396150a42650f8782c543eca35dd1aed57d9614d20c55072a835542eaa16e91d6082ba4523216f704bd82dec3ef617cd0f708376c1076093b0bdd827ec1ace1fdb045387b9c2dda16dd17958f9049cca1f25064792e849aa248513bf853996f4ca1f0f2b32cafaccccb2c8716a089372f4cb4a6506479a9961ab24d50a532c35c412ca52658b848f76c3f094265854287c3c5a7a2ddd126e531961c8a0e38ba32c20043e120ab10b5892502f0cb0b7b060382c1c188e39451433541963f0e0c4706ed820ec13b6172705fd8a2f4974157a5998a8cd1acf4b) (ReplayFast.packedGroup 6 0x8bd20be85a0ca6fa09a53f3e87db43fda09ed042787bdc843a0c4ea9bec2c943d2a7e7d0ff6827b4109e1ef70f9282a3c105a597d0f429da72b2fb0e3904fd8376c130e08e7155b585f62dd2621ca0bedd9f4bcf97e7d8416971f2bcfb0bf304d2820b4d8f9767d8fb69c9f43fda084f0f7b85da43dc217cd37da5c9f63d2a09950ff68213cd6d21ef6ae3ec2fccd8fb0d53064290ef4bb7a084f04619664410760bfb05c385d9c1c720d390f6985b4c2eaa0855054285a144b0e2f1707138249c1bb617db06338239c2d761fa7131750ef62dd21e853d06576f62fa217cd114a8223c150a698d05349da743ded59bd8600822241ba617d13f6e838442e221f11044883244142e171706cb8215c2dae09810bc087e2418927ddd0534831541caa1755048b9a4f4f67a0e57214e88a54192e40bd05088d24c10760ac704e382b9c8e7940bd86e9822ec19760ddb0bed85b1c11ce0cc7239ecabf4ebd97b3d8fba94274fa7a5c1d328e87c94160e3fdf0b4b5f4f64776083b05638271c15ce0dd33d1e99db4772e7c6d06595a4f61ba617cd072b8230c847a23bb041d82b1c138e0ae73d1e8ee5c3da67c6d3af65e8f61ace1f6706ed828ec2e4e17fb0ba39e5a2847b16dd2e0e87c942d2e2087041d82c1c158e09c7057382f9c579e64c93c6498e14a7ba0d6705b38376c2fb60c7b04c385c9c3f767469382887dc41a4a35a50bec99fc2a7bb3b970f69925b44ea57dddbcee8395c4b0e2a27041d8229c57be7d6d10f15e7762f9a2295064b9aa74f75a0ce70bed8341c579d7eddb8ce95e3499ba7f5d0b9b85a3c2d5e096f143782a14139e558905d785f34e4920df70bb48b454662a520ca66ec20043e12088106408344419ae286f070b94374ab120a56a86ec5f34849246492f305fd76f4ba4b5d0feb99d74d282080eabaecd4b441c1675d8be68243c2fee22950542827da96bb08010f8485da4b4ba1f750be687b84caba1681055885ac4dc39655d856e8274c9cba093d0b618370c13ba1fdd0542828bcad6a34ed0b8a938729cbb0801056e9da742daa1ed51cad5e976d2826374ad2ed2974d28216eea52eda5046d6a0db7064f99e746fbe083b15198bc5c2ece2bdf1f208389c9a9216d334ce8376c2e3e33db13df9de6411ce605904b185e54dfea09650b9759e76be2277b9303085a0cd33a759d174888db4cd6a0b8b0b8f8cf6c1c160a4b21c45d6762fe60a0b0ff98382c1756174b2bf05a6763e4a6d710b975c67675823ba70fbd820ec127608a70bb387b9c8d39769d8fba85f34b2ea5374a34ec8b047c82218aad4ede9d413ed6a9da14e8269457be083b048b96642853b1ee10bb482694e13a1755344e912742dae489ca24ed8524662a5f113db45a276142e489d91609f072e13b3a2715ef54276134a08c32b6087b4c10760d670fb382c1c1bb60a3b0b9385fec2e8e3f470b6e8a89c14d21755328e87c342e1a0b390b9c8320c3dfa0bbcb28ec3984b83a09950f928af3c8d0a0c96b88ec20043e120cb1055885ac4142e6e1d84bb90d229c3b17690f7082bb446da3b9f05c587fcc1c1617f306a58292ce6e9621d8f4295e32843b5635198a5f0767582578cae0ec3984d83b0c01044487ffca25a17110f888224419220d490b8b8215c11ae17810fc48312417e60c2d048b8230c1ba6672d36d68204ce3da55ed0b938229c1bb6083b04638359c15ce16d304299d7b6ceda0cb2aaf6de32414ea0b9d0f63907342fb60ce71ff95c7b61aae0ced3bfa8c39ca81a605904258312c3fe60c0b06a582aac13567ced0baa82a144b0e2a2724b69f5b46fb57ced8b6e8374ca8da1f7924b696db4fada21e3041d82b1c15ce0817151383154ceda0cb3042e8e6443e9a0bbd0bfa87df41099676d86e9831cc10e60c4cadb6c7b1c138e17db041d8339cee9a2fdf0b4b5f5b62dba0dd336369f1b4177a17130f9a87df41966084d2a648239a92db0dd30bd185c9c3e4e08a706ed85f6c107608c706b387b1c14ce0ae70b699b1b4f8da0ba306598233418e617f50fc65f1b61ba60d7332965b1b62dba0e750b8182332a8db0c973c369a1b43e4d786db8368339cd0db17db06838983ae0db16dd06e99eeb418aa275310f1820ec160e09c705028abf42eb22352bdd6c374c4b0e343d157e8249c196617db0639821cc198e0c4cb6d6d5b043da6083b06b382d9c160e0ac704e382b9c17ce0ddb0bed85c9c3f760a8724289e3241aae0ced3bfa8c39c2ed2540d04258292c3fe60e0b05c58a89c1caa1755382885b741ba60c55072a8c9eca15a0c97157e82814196617593c10542b62dba35a505de87cd4109a0cfd3bcc83314745e1696b396c374c8a5a17270f938229c1bb617db041d8359c3d8e0ae70b6987b4c76761f130659994b612e60ccca296d9324118e0ac706ed820ec11ce76cca896c374c3ffe662d05f9827cc2de60e6f06598f56c15cd662d84448374ca59a46cd33669eb3414ca09af0424824cc185a16dd04618e26c10220be104ed838ec47c60ddb049d85eec190e094706b38329c3da6081334e692144b79a0a5305de82bf414ea2dfaade6c21bc19da30e72ccc8212c18961ff3060582aac135659cd1aab834bc158a0d7110be8e172b39b55851e1d5a7362dba0c9305de87c0c2e6a2dfaa0e6c5b4c1ace0ddb06e382f1c5f4976cd90f18efccad8166cd8f47910928d9b0bf73d66d2b3475823d5b05bd52b36185a30ad1c4d54b363ffe0e6f221250b363ffe45892a068367ad99b088906e98335415ca0ce50b7285d2411720cb306e88aff2e19b1fff25b48227ac19b083b0573880eafe9b16dd06e985c9c11ce363abba6c7a94ad826ff510f151d361aaa6588bda6c2b7413a60d532bc6834f4167a16e30f7187f4c13ae1f773fc69b934aee9554d8b6e8374c13b60e3b11f18376c12760e5306298359c194e0bbd1a89832cadc9b1f750be682c3c2ed21ee133d29e9d42dda0e2f2ed0960342d06098b06c582e2c3fe60c0b070585fcc3ed61feb057582dac909a67f50bcf52136c09a1eb5047a91382c09b)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17f304058282c161630e70ff98302c1c16170b0b8a832542e4a098b04258232c193616db0455839ac10360a5b0ba58336c11364a53040485bc4d4a766b916a95294e3e1209d31d59829c41b1217510718828ccdbd20a23065188284172609130fd987cb4155a096d06be821d480a716b919785fe4e13a60e61174887d8412c217f304058282c161620610ff98302c1c16170b0618828c411960bab0b6d87b2c2e960cdb044d9124c2e2a0c95050483024efc652930baa82154dd2664e916a95ba4e13a61ea905199b7a4153a0ab3051187c8c41421fb30bde9e78aa527310f041d82dec1a4e3ac12df187d242e3a35a13ed087d72892777991c6b8aea45aa56893844485f3c6d6a731307308ba44b9c2083b05bd833ec188e0d2705738eb04182a0cd52df1820a478ad731384e99d84c182a0d593f0985cbc3e4a0d7104b28c3bc61ce540d3c89c212c18961ff3060582aac1356217d1e6d82112fc27735121728f90464ae3ac0bb09c5c941be23d97187395034e632084b058a825943fe60aab06d58266c3eb60985231a5304e2ed216e104528977ac8275813066b85f3484415813840087c242fa2401327f183444c7694013840087c24bfc70ab10b589f8d29fc75ee328f15df8ecfc60ca336f459f8e15ba09d324f185cf2b7c7088906e98c43c10760b7b05738205c2e920a15062e8ca7419660c530fb987c8cdbd179e398b2828746cce2cbca4f1c244c146571e39c6b83622a3c717cd04f69ab84181d7ee38ffb97b8e2ed2769cb771c300411121fff0620829041c220d49050b8365c11ae16d705eb85f5ce1c61f6d2471827b4190a17cd06ab8245c5b3a1ee10bb48f894f70148e38ff68395ae1c70c8530715438e81c60e56b071c20b4e14540e386169c28afec71fed28a157d8ed8866362b7b1d7074c6c54f63b46a820ecf0c957638fff82d7c3ebe085f23318227ad6c71fff073785dbc15de57c2b1b1c7ffc8cc60ce306eb85f5c11ee0af70567823bc123e08df0faf8321417e609a512018359c3ece170f06ed828ec2ed209db0ba39cff4f12146638fff87f34c4c60da506cb822dcd0c60a6eb131c7ffce8c60bd7067b833bcd0c6175eba31c7ffce0c616d705bb82dbc1abe6863923d96e24ef8570638fff9328c11e60af304ca83654172a3e250fad8336c3fe60e0b04258282c8746099705cb832dcaf860e6ea1d1df28ced464da336d1c2694b3794da386008222419620db10bd88305c1c6e1eb739118355447760837041d8ba4415ce55232751d50343f6d76a38baa8255485465aa3071b966f2b54759bd06588305c106e5f11366188eea85471eb72cde5f28e3ffe08d7073b985a2994743c30f828300411121fff3f91821041a9208d73851c2694814550a3865285da4f94940a386a99660afe471fff3de195c8c1cee0e6f30b455c8e180208893fe1839241b020aa536918f00415ce083b05fd82d1c114e7968b691c8eec10760ae724915548eaa860a75166989dac3e4e17db0be35248e11867a3d1dcb87b4c9446178506e98314c1ca60cb33fa685c4c1bb61efb04fd987542e714a23b84082cdae44709a50b6e88eec743a083b069382b9c41c208dd04618a7142e1a1f0d15368359c1672173906ed8320c3dfa2396bfe1d5f0cbd0677e105aa9440aef871fdb2b6155f0e3e6e1e8f04d79450af7871fff060b8265c3eae5e83123d82694f69943c3858285d543eaa09550fff9a70c83860cb1050b87cdca2060a76b4e1c7ffc1c220c1704cb97f043ead41c38fff91b0c2e2e0e370f479440c129d56c385a38229cb48546c38fff94b0c10ae1eb704d797f042fdd52c3844487ffc99860e491c03839dad987083b2c645330e111216dd0fff9c30cd1860d4922248235ad1871fff28a18383ae1871fff0bb49bd0c9e860b972341839bade870ca5342153d0ec2d20c01044487ffc2e221f11044883244fbba08d6b9a1c2dec2ef66343841d828ec114e293d1e678e94a9a8708ab06025d50e8cea1726aaa1c29d42e1a09470ba38376c147617270fb38b02aa2877c430f8f9090c185a7b0307138349c1bb6083b04ed85c9c168e5a439e679380c3e1a095516df832d470e5424387169860af8877443262185ebad88716a52e0e5310ed3060bf6ba21d9c0c105a70432421832942ed26843b8e49d322908709a52cc15c10e80860d5537418203a8087262704075fe0e180216dd0fff8375417aa0daf05f787fbccb061eeeadc1c274c6e9e75c917128d8dc10560c2b0ff98302c14660b1b059587d94c6d16583871682fcc97122dfaacc1c2fccb3796983ba419060c1c5a786930c1d2b24f6054183bb419fa0e1c5a72c8af41c3554dd07175523209cc0aed070b6f04d282fcc8d075ad905f08204471365c1d07168276c3e4a0ddb06978251cab096c8385e69fa92990709a53e7e5d20e19de0e5f3c4185d544c4d7883b4418eb044c4d688385bd820ec3fb608a734815820e71361fdb041d82dec15ce3ac11e00830b47eb5670385799580a8e070a8505175ec0e11120dd3040e83074b5917303846a8ee9aa607084b11988e7d413a57d0397d696662ba072ee705195b40e7c4a77f5066d8382c14162e90a281c93447ca2172526ba5a40e71363ccf06169380aa2073f5b1bef820ec168e08a71e678e9ba9c070c01210185b72ac0708f3044a82a54132a0b951f128dab419b60e0b05059b00a84070bfb05a38229c679d6c038b6e9000c197a0abd38019100e2d9a17cd054f9a00eef223d5b3de45c00ebe2247a511a382a7a800716dd3efe87af42e1e4ffd84d28900c1ace1f6706ed828ec13b617472f889cff62f9a1e9f04618e26cb5c17dfda97e9abf49bf96dfd84d2985f29bfb51fd04168df7c10760b47060085b74134a578d2a1096972a3fb0c010b6e835547582097b06ed8251cb5fa0dd505ea87bbc105a2dfaad7ec20b4b3796afd9f2885bb456cd72fd8be691e92a5fb09a5041687fdcb3797cfd8616966f2b9fb0c010b6e87ffc10320c19050c87c5c126e0d8f07278353c119e1ecf05c087e043e7a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x581b8b6e82fcc3fda401b0f5e921ac4805401ba9d59fd8affd70c0104448390412820cb104d8836c417620e4904a485ddc15ee0d810bc482fccedd61f750ff69198c106e75eb8f9282cdc182208c3127b820ec3d760ac7069382b9c17ce0c2d1a1e83954ddd74f85055c82942edd70bb735b4820dacdd748eb0fba953ac85d60cb10be6820dc2ed21ee137da50bae10021f092ff19b3aee19a778b29b485c3aa9d708010fff87c04182e1f5706eb94e2a91d708010f8487ffca2d6091106888305c162e09970fcb82d5c3eae0ad706eb8295cbcc20bf30ff685b34c6c60e61070b85da41c62779105c5820ec1c160a4b0b84835c4152e1ea510435c5ae163e53aaa8b5c7ffcb4d60cb1051b87cdc2d6e0877053b835dc11ee0db73d35c7fb4fd055a6b8b6e8374c3ffe5cfd3125941ac3d7a0de305f1834cc16660af70faf8230c88d709a505f987fb419a6486bb1b198b241acd506b8b6e8374c3ffe5bab055e87ccc1166177705af99eae17e61fed04169a00ab7571fff2fa598eac3fde53ab8ff69fe0ac75765ab04d2936acbb571fff3fb18217a9b571fff37b187fb41c1d65ab8bb49daaa8b57088906e98c2f4196608b906f2970342e9161ab86a585d2c3fe60e0b04258282cb33176ab8f8487ffc118609a53fa5839bc10be1fcd37b1837b41b3e60593695839845d220a0b070585d2cf1560a8527955e2ae3e121fff2744820ec160e0c470573880ecd6560c553d9593cae185e78e123958aea4e3c5472b840a9d662f6570d592f65988aad657432b060a833541cca7099247450cae3ffe0c2f3cf49e382da571fff18739503410961ff30555907a4185e0a8523e585e14158a0c152ba48356442fa083b062382b9c4076622b066a83994c93268e51c4d83864b0a209dab115c30042dba6fcb059c827ec3ff60ddb049d831ec2e0e09870b9387d1c170a0c2505129d1a410c20e5327f083432df97389b2a65830ec170a0a3b044351f2e3ffe7bcb845783054ae920d59041d82dec180e0b07062382b9c40766ccd2f6582f84713609db05ed8376c2fb609fb06b3829ec1b0e0e3934258a63abd9716dd06e9977e4167209fb06fd8376c2fb60c7b04c385c9c2d4e684b05de82a6415261f3504fe8334c124638a4aa65c2f8471360bdb0bed829ec1b0e746906125c32ec1960b1530855832e3e124e4b0bca5fd2e3fda6982afa5c300411120dd30fff825041b620bb10bd88392412920e7705f987fb4118609a531b183984106e176904169792cca971fb722a5d352414ea0b9d21ba89dacb59217c7058e85f6c19ce0cb2af25cc39c83d2764aa725cebf4f415764b869b8d5ac130e0d8706ed85f6c1ace1f2706738923aa4977f8328a15892e3ffe089f0f7782a7c3e3e0bb70f4f92e2aa8970c010444821041692584b8f6b9bb8ad0970dd316668394ce8d20cd31dee8224c13460cb2b7c5c2b9cc68616e6bbc5d4e2c3dde0a9f0f8f8213c14ae0c8525c5df10ce717082d374554e2e1aa617d1064285f34bcc25cfd2ac5820b4fdc5558bbcc5820b4bdc60d0ebcc5d862ce316698b841697b8c141d718b84169ba2cfd15618b841697b8c17ed7e8baed083554b3056e8b840087c243eda7b0b0f4b85cdc12de168905d78354c190a17cd04f687ebc1bee389d10ce85da43dc22f1504b582dac2ed61ff307058342c2fe61feb048d8316c17160e4b212495034132a1725181a8dc0c3d017b0b8f829904c1b6e1eef0bd78213c193e0a57155285f442ed24c130b969b40cd9920d5305f9827b4134a171f344987de48415610b84e98212c18961ff306058352c15561f5b04d58f36c6ef97a0b84e987c941ae244e90bca8242416ca3230a105c200411120ab93fc998d4c83d21715064a85c943e4a172f387987d6c11b60cdb056d87fcc18160e0b0b858262c10960d2b06cd87b2c11561f1b0fa597bcc11e209f10b7887a045aa60b410f4887d241c620e51266987e544d0a0a15070a8224c2e9234f105e18358c3df224e6af79c20043e123ab30fd8829c412e20d890f40824a42ea21ea90690838c4153a0a91335985f6c1c8e0b6724798208c1ac61f233559916cc3ea634cca479ce03415b970f3840087c2413a675d3329987ec414e209710f40834841aa20a3305598288cde661f2306519decc3fe6098b06e5834ac193616db071882a44b4e620a115c785c6c3e360cf906058382c15161ecb0ba587a841b1216b5049487aa4cd660a9d0bed9aacab4e717bd04898c5943f661f2d0556835f42d72587316a982d2c181608ab040d8346c65e23d32ac39c24a4cd6617db22d982a743d5209cb07058306c1cb60b9307365dece18021f0904448352c2d9627cd06c487aa42f7a0929054e8c5948b6617db05ed835eccd660d41042885d228b6716dd053d837ec1b0e0e4705b39aacc3fe217751a668340c11b20d2504928215498c966b38444835ec11f63ac11d8b5aace1b761ec705e882b32a5670d9b05cd87e6c3fe60c0b0b8587cac3fd60c5b13e682a6c3db61f8b05c98244c1c621fb30f9682ab412da405306be5bcce10020d6306cd82e6c62ee1ff3060585b2c3e561feb048d8316c3db60c05062c85a84172627cd123e8244c7419653384e98eacc10960c4b052587fcc18160e0b06a585b2c16360ccb0f6d82e2c2f365a333529598ce16f60d271d6087d72b467080104e98374c125217510f54838c414660a9d054887a4415660a230f408358c1a421f23105085ef4122631650fd982874efa60ddb047389d14597977d3860085e8c118e0e270bd387d742e460e550baa82ba475820a4d100e82dec3f82083b18875d74e10021f090478827c4101216f10f4082d043d226ad306c48352c3fe6098b06958366c1c625ad305118ef4c3df20d62ad69c28cc13a56ad38fa49734c99a60e5107188262ccdd20d8aae69c274c521e2684a669c30042dba5753041d87f6c10f6168705c38229c8ea60d410fb8829543eb20d250fa98394c798a0cc4aba9c2dec758230c4a3a9c30043fb608a71887835047c821f5938a858d4e13a6) (ReplayFast.packedGroup 6 0x81b052d8336c11363e2506a99036c9a4e401b0ff78217caec609a5046187db41bda48eb06cf832542e4a0c0924c39b7a413a60dd30f918328c41420a3305c98256410ea17bd05598c4041ada3165070c82a74fa4e083b05738205cc4920cb2be93c5b7417f608a71d3a5349e180208890fff8250412920e772c93c7fb48cc569278b6e85af43dae1777060f961ec64517e278b6e8374c3ffe788705e19d09c157a16bd0f99822cc3dae17770ba78307c16be3b113e13c20b4153e0bf30ff69a00ae84f1fff2813827a42e2e0e370f4782e3c149e6f0704a75409e10020add274394f1cb78e16d50f6a85bbc603a1ef5194187e8cd6915bc7ae7e8ec44c4954bc7848f8ec443d3d53c78b6e8374c3ffe1f7534e38378c17c60b330b9982bdc3ebe79c7841687fb4dd0d69c78fff9eb1c15aa1eb70bc7826bc1bde17ef0ff6830b4c6c646c73363c2c94814546c784d29b072f58f0c01044487ffcb9fa60c704a0826c41b620bb10bd88392412920e7706c085e24185a0bf30ff698d8cb90e0e632f885431e990e66dab063d006c3ffe0e6f0ff78217cb50e65690fe69461c3eda4c13247582c942e4a1f250461822bc930e404704008ef3c1446082304319266cd5360b410f48825c4988e1f5904ba94a6c2e4e1f2706ed85f6c13f609470f9d834e41a1a0e190fea92a6c11160c0b06c58312c1c623ab30728823c414c14c4786008350413b60e3b06ed824ec128e0aa7065394c6c8b0e0e7506865011e1ba6080d060682f84713609db05ed87f6c1c760ddb0bed820ec12760aa706b38369c15ce0ca722c3823641ca60cd305418224c7a8945878b6e82ef4531e0a9304fe5261e3eaa4f49101d5461eaec65f6305928e26cf50e1fdab743c2694cc214e8786008222410820b49042b9bb8af50f60cd112756a1e132a77f504d287db4dec5528784d28230c10960a0b2bfd5721e890e66eb2643c269411860ced33fd87eda890f0b253af55e21e3ffe430704f485c5c1c6e1e8f05c78293c129e174f3783c2b3cc60e1f8f04169cc1c15e60ca514c287db4e7126362b983c2fcc3fda6da2b183c7dd4fda94307840082b743ffe5607056a85b543daa1eb70bc7826bc1bde17ef060f8247cdc0e17cd11f287bd451ca6614b703c5bbc9c0f0c2d0ff69c28aac0f0c01044487ffc523e544b1de78ec44b9fa16cd05e69e7ec11e60af304ca8f894785a1f5b0ff98212c8bf647fb04a0836c42f620e4904a4839dc15ee0bb70ff682694118657fba75199fee8a960dd2a3fdc5b743ffe63fb0f5e87d7c3d3e1fed27fe58feec49677f50fb69fe0cd6c65dab264190e8c134a42cca2fdc5ddcb0f579fba7dd9eb6c1802088906e987ffcc5f6094106d885ec41c920949073b85ddc15ee0bb70ff682fcc118609a5336d833b4ca9562fb86e987ffcb0f664fb059987d7c3d3e09a52c0d593eec49658fb05f7976aab1f71fff200d839bc3fde08c304d29ccec1b3e0ced3375832542e4a1f2504578200418021f09332d87c8cf0f620a1058d85c6c3e36089b0ff98302c1c16170b04c58212c1b960d2b054587b2c2e960b0b15c787be419f20e310548836443d220d890f40824a417e21ea9069087a8475660a9d0b5a87ec4d56617db05ed82cec1a82389b045a8b514d2b5787b8bde9deeab0f716dd06e987ffc157a1f33045982d7c153e1fed05f99100a9f7708a52dc15deee180208890fff962ec3eda0ced275d825041b6217b10724825241cee0af705db87edc17e60b9d053a85db4178e17c70fe38376c2fb6083b06b387c9c19ce2a2706aa890aa9d7716dd06e987ffcb9760be30bf182ccc2e661f5f0f4f87e7c17e6212710f89de42b9771fff3fc19450cd6c6085f044f8367c134a733aac5dc7ffcc49666eb0592832542e4a1f25336d918ec3ebe0e6f0ff78217c1186733b06cf9996cd4760d212e9d5ccee1bda4ca322c48e26c74ce203aae9dc30042dba665b276d87c8c116a0d4105ed87f6c1c7617db041d824ec1b4e0ae70653880ecaa9a0bbd05fa823641ca60a82a31dc374c80360b332c0d5a8ee3e127bdb040485bc4d07608310f7c825e41a56172b0ff98342c1a96359105659d0841b11683bafed87a441a6a1719071892a6c58620d8aafedc20043d0235a10bf9836443fe6098b07185ef6e10027ddb0f40825c41a6a17191d598f0c495357ddb8bf98202c14160b0b0ff98302c1c16170b04c58212c193616db0455839ac10360a5b0ba58336c11364a52a76dc348413e20d51356d59b6e3ffe5adb073b5eb6e194a46c8ad6ddffaccdd56adb8b6e91724cdd60b25064a85c94ccb61f23306d8e26c17b60e3b0bed824ec1b4e0ca71e6782ef41ca60e753e0d5836e11865f5aa06dc7ffcb5b20e6eafadc30042dba1fff200d822bcd2b616b5073a82ef4531e172706538376c12760d3b04fd838ec1a720d4106cc87a8419161ff304c58212cad35695b860083434c2b62a4504a35856e2dba0d0d230d87d1c177a093b046c87fec1a71665b84008358c1b360b9b0bcd87e6c3fe60c0b070585c2c2fe61f2b0ff58316c3eb60a6b054d8292c3f167b9b302d82cd43d2209c11e3c5816e10020add04e987b741a6a1e8104f883544756652b305195ee6e1002799b0f40827c41aa222451d59838c4180a4e9b0b5c831642d420d7d05c9832b412d9799b84b88eacc2de23176a4cdc274c1aa24e9b0ff98262c1c620bb918be889129d371f2b058d923caad3709f106a88eacc1c621fb128305aa6edbd21e80a54dc25c43d220dc0a94dc200415ba16dd298d83434128e1f4706ed824ec2e761ffb069c82a64177a0dfd0b9e9746c1636171b0ff98302c10960c6b0fe5822ac166a09590f608301475660e5104788d312a63716dd0fea87cd478a65d1b840082b74779e0823043185cf41636171b044d87fcc1816170b0f8587f2c11560b0b11c782564731e1e8105dc825c41b81461b860085c9c194e0ddb049d8251c1c76311306865086e18164d42be0dc236415055c1b9c3087d72d8371f090fad82b6c3fe6170b04c587d2c40d9)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb390fd8827ec7fae0ddb0ba485c9c142a0c5d05de9955c1ca63810b927cba44a8ae0c31210d8202af89f1f09044498a3c142a0e15240785d24caae084b0fa482a743fe60d890b6585d4481a1404f869582cac3fe60c0b06a58312c901e628eb3c7cff5c2e9209291e9987cb455314b8f856e9a52441420803060250e3e13a65c1b06e95763e10020c01047d9ea3c3fe617f32f478eacc14960e0b05c5838c415221e913359906943d015e8f8400830043f620971071487a0410a2249cbd47c262c10960e311d5982a443f6266b2b147c7c2411120cfb069382b9cd61e2e910604828242fe6080b0ff98302c11961ecb3b8785d2412520c5d06c487d741b227830bb87c7c243e92171d06c487d742ea27da0b587c7c24e21e1f490b8e836243eba17510b7882a743d5216cb0ff98262c10960e311d5982a443f623fd6b887c7c24111217490494831741b121f5d06c8829c4143a09c906658302c1b160c4b07189603c7565520f8f848374c3e92171d06c487d742ea216f1054e8217419660ab312295603e1ca208f118625203e3e120889050a838542e9265570fa482a741b1217510b7887aa4756616cb0fd887fcc7fae098b29a454fded9ee7a6b0b7750fde2dde7ef70fb6827b42fee17cd0bb487b84f692327506b582dac18160e0b0bf582e2c62b61730bf7bc5f342fee17690f7087bd412d60b6b0ff98382c3eb60b8b0fd585e6c7c4a0b310b98820b4cd8e2cfab67bc300411121fff389b85f4492ee09410658826c41b620bb10bd88392412920c17071b839dc2eee0af706c085e24a6ee0bb70be6820dc2ed25f1129b454dde3eea0e2d0ff698d8c1cc20bf3041b9721c132a3e250fad8336c3fe60e0b2943525de3ffe667728bbc7a3c171e0a4f04a785d3c159e4e77b18387e3cacef1fed371b599de2dba0dd30fff911dc197a0abd0f99822cc15ae0d7705af99eacef160a9f0fb685f34ce066c0ca23bc7ffc836e1f5f0fab829dc1cde1fef042f9d55c876e4fb70fba9461a9f6f1fff044f9c334112a0a9504ca82e547c4a36ad066d8382c141672fca1dbc7db4cb6e624b386685f347c4a3a4328ea596de3ffe0ded070782a14134a08c3249b87ffc3e4a7bcaa0dbd6adc16ae087705f78257cf56e1f6d3bc587dd4bb557ab7b4c59450ab56f74b70f9b85adc11ee0d5305f9932dc3eda1fed2009836da996f082d36d15d2de2dba0dd3219b96cdcde6e0d53205b8378c17c6173304169ba1a816f5f3730c59580abe6f17cd36065bcde2dba0dd329259892c1bc60be30b999e71ab66f09970fcb8375cbcc217cd3f418295a866f1f6d269b8375c3fda778aa69bda4dc3eea6ceb3bc582e542f9a5f110b875a4de3fda624aa49bdb40ccdd5713786008222410820b490b8b9612abc6f5dab0f8f5b8dec1066362a71bc7ffcc6c61f6d251b83694132e1f37210b839ba946f1fff311b87fb414ed62378fff970dc3fda0a6eae1bc7ffcd1921f570bf78383cda061fff2ba4820ec16f616fb058382b9c17ce3d0f316b87c94115e0ded0461977e4dbae1f59046c8a63c2e7209fb06ed831ec130e1727331299b5c76ad6dd78b6e82ce413f60ddb063d8261c2e4e71d707298f314cdad71d7860085b741ba60d2506699d1a410c2089305498d39ceff166d78b6e8374c1ca60c5313a982ef41966092323fc58b5ee9ae65ab06f68230cdaae0d592f655d35e180208890b6e8374ccb560ded04619b55c1ab20b3904fd8376c18f6170704c385c9c170a0a252106830941ca6275306599d1a413520bbd0bd087ba456ae0bc91c895b55e3ffe595706175d55e3ffe7c1706175955e1ba60ae71e009999ab2af1fff30ab8315c136e716b0ff75855e3ffe6f970faf839dc2fde085f265482694dec61f6d06f68367ce81a605930d59115c5d2217f30ff98212ce8ae17e53e815d15eb22e5457856e8200c9e2d4457987389e9c10960a4b0ff98382c3eb60b8b3b709fe5e13a6779910fa5be5e180208892c4b836c42f620e4904a487adc15ee4d2705f987fb41cc24ca93ecbc2b743db209a5071699fec3f6e0ced1de6986acc0b23ed338658212c18960a4b0ff98302c1c1617cb0fad85fac17165917040185cf43f7a087d063e9325c12b2671706a8823e41c6209b90bca5325e13a617e5157685e5412e25d02bc4bc2734801958978b6e8374cfe2e0de305f182ccc2fae446abf8bd005c2eae0def2ed553c5e12c22e911a5682562ce2f1f091f698212c18960a4b0ff98302c1c1617cb0f9587b6c1716095906a88d64416620e3106318dd846f4d5917b70b8ba4410160c0b04559d67418c60c31239583012dc2f1f091f698212c14961ff3070587cac1716236d06319de64180a6a210bca5085e135e7f62be0bc7ffc86ce17150f8a82254ffce09e9071b82e3c149e094f0ba782b3cc60e1f8f200bc5a94c3cd7fe7840082b743ffe7ee7056a85b543daa1eb70bc7837bc2fde0c1f048f85a94c3ce16ef180e9379c3dc217f6a6f3c7bd412d60b6b194187fcc1c1609f90b7c837e43e560b8b18a05879e3eea1fed37b15fb9e2dba0dd30fff9512cb9fa3b11397382af43e6608b30bbb9f09c16bd72e78fff95d9cb78e6ce704db9006c3fdd6ce78600822243ffe7f6706d885ec41c920949073b830b417e61fed0b529431c106d7f67aed5923ac3eda514335b19461aaecf16dd06e987ffc1bc60be3059985ccc15ee1f5f3ce392f1a86cf72670b878343cb4ce1f750b7b93a1cf2ce178f2e7e5e59e2fee1ff723335a59e2dba1ff5073a8a63cea860bbca0b3c7d0c15321f350686827f41a8e17db0b535999e648a6632a333ca9ec106e7f62ad33d8dd49d0e17f72de35c99e2ed27e27073085b843dc21f6104b09119c3f1e0e570b7796f1a88cf1fff3033827a4171e0a4f04a785d3c8f4d60678b6e8374c3ffe7ba70f5e826f41a660b330faf91e9e3fda6362bdd3c7ffcd24e4e873ed382b542f1e0def2c9385fbafb4f08010fff973f464521e8104e6828c4186217f304058282c16161ff306058382c2e160d2b0fe5822ac1cd6) (ReplayFast.packedGroup 6 0x971053887a041b120cd10bdab6003180308010404827c4582a1e81071a87e442dea7421043682c4c1759d80184e987aa414660b930b4e891f4115a1f2d065685bd414c61fb2d000c224ca7bdc0018be8a0006105a5ee2bfffc20043e121681055885ac43d6216b706a99b3dc2d06331505f982c6c3e361ff307058269410960beb066d87f5ca3fe40a336fe85b343dc23f6325fa91d34e23951ff84e987db475660cf504d682eb43d663e80bb7fd1bfc2d6e4e0706db51bfed5fe0ad5200d87bbad5ff53f70b41959dc2dde7c430fb68203c154a1ed922bf829a418aa0e550baa85ba4758208e9148c835ec16f64ca90bed820ec1b0e1f070453827b42e3e4d7f0b8a986acc0b25d7f0bf29d15c621e492f1f699c32c2e5d5d7f8be795c54791d4d7f9887924bc2e5e1f25331f515feb2fe0b952654565fea1460bf304f682fb42e3e503f3b3f505fe16f60c0705838311c15ce6cccbb3fc5b741ba60ac5209f9eafc2ed25dbf0bc29fefc621e5df9041d8311c15ce0cd50b72832cc18a60cd3054982914128a173904fd8376c130e172716ab90832ff7f36b530d598164e8ae30e71f2b8fb4cf97e084b052585e543fe60e0b0bb287d6c17167f97164a576fe2e5e0d71229f9e6fc6d6a61ab302c9d15af37f61ab302c9d15c5d2217cf0bf9835643fe60b390425827ec12120ddb047885c1c130e4594bd5fc398461ce3e57229f85cbcf97e176929818fb4af97f1f0904e982c543e2a3ed304258312c3fe60c0b06a587d6c19960bcb059587b6cda7e081505198362414e27421040082b74144623df1bb087a0410fa09f134a48ae3c10061ffd057c87a82da7f17cf1b5a835645e364f6339a8514fe13a60d71309f82c543e2a3ed318779e44ac27f17691d17504fe17ca0855060a838542f9e5a3f0b97998fe2ed261ab302c9832ab47f0dd30bc2988fca7be483f1887588fe1cc230e73c1f85da4a14a60592ccc8212c3fe61f5b3fcb5e0fe1ba670d527ef920fe107608931692540fe3d2a1715064a87c942e4a69df0b9753f7e13c228bd04ed8376c13f60d67066985f141ca673df94c7838e2a7bf16dd2efc8334c2f8a0e5306e287f14167209fb06ed8261c2e4e3cc5159b5a77e11120dd30be893b7c2f9e36b5178d83564182a5b34a76fc7de4d9067aaf042a82954d4be60df041d82dec1a4e0ae73a6f8ba4414160e0b0ba5820b4c51d74dfbc4b820b4c51e561f0fa58298c2e16675f056d85c74871d60df860087f6c17f61687045385d9c82be30cd148059d7e11120add04e987ffc16f60afb37cf85d241a960b4b0ba587d2c12520c5d0ff98302c1c16170b331985b6c1156081b068d87c6c15b6499ea0afc5b7417f60b87045385d9c1a720a9905de8394c144a0e4506695a97e13a60e610fec820e4f12e082d380f9587c14c6571f384f824a418ba779f16a99be7c1076087b0b4382e1cc56262ef04258387444616f9f85bd8349ce21d779f856e8274c3ffe0d4b05a585d2c3e961ff306058382c2e16084b0b6d822ac10360d1b052d87c6c15b6669f041d82beccc66499f850e828cc1b3a1fb3043e9a524971e17fd0ffe83944ead20d6cb34fc5b7413a61fff043d85a1c170e08a724288331410261f53054983494177a0a3306ce823c41bfa1fb31d5982e4c3e5a0e6cb84fc22242e920d7b05bd85f6c10760d8704538d6dcc6dd571f844482e243e92171d1ec69047c3e96170b056d9447ccc661f5d041d8249c2d0e0b87045385f6cc6de0cc706f387d4ce0a217c906625447e13a6386106e95047e5aa617510b789763c2fb6092729075587e15ba09d33bdc88db45a2a098b06c587fcc18161f5b0f6d96d1410ba0a333cfc8288c2fce176306ed882841c4e087d1eee87d72e03f088904738339c15ce1ee706ed85f6c1076093b0bdd8321c1c4e0d6706c38299c114e1f7b24f788db413160b8b0ff98382c1a9616cb052598ac45aa609290b789dc3c2e9149ef84448274c18c60a632e77921442e920cc504948317410261f5d050e99ee4c5de2d5306a587fcc2db62a98b177c364414e237573158573be3e1208890b6e82e243e92171d0fae8e23410ba636f0fa98394c198a0bbd0fd885ef4b6de1f2b045587fcc1816084b05a58d09475655b6fa5c790dbc2ea20a0b1a008b54ac6df36b7165250dbe10020c01044482b742dba09d30bd19a524971e0dfd040187ff41aa21751041882ef4174616df0f408b54cd8360a930bef8352c198a29e505ff87fcc2f920ba104ff834ac15be09df067f835e4107e177f04e0828cc187e0a3f071f824fc1a7e0b3f0b9f87cfc197e16bf04df82efc3f7e0c7f06bf87dfcd35e0dff0bff87f7c3d660ddf04bf829fc10fe0b7f0bdf823fc1b7e1eff0f5f82f7c157e08fd045f87b7ad35f16dd0b7f82bfc11fe0bdf05bf823f41cfe1edf043f822fc2f7e0abf06df87afaf55f0c010b6e990342d9a0c63053182734e49e69cf2097820ec3fb60bfb0b4382e1c114e17673e9791cbc177a0a990549838e419a61f590be282094178a0d41336285dc449ed472f8600823641ca60e390669832641c8a0d4104d082492fa5f16dd06e99ef44925e0e1506598224c19a617c507298f3141c71492f8b6e935448ea608d93ae8504be10020889056e8274c16f60cfb06238349c15ce7c4f20278352c1696174b0fa587fcc18160e0b0b8587c2c109616db04558206c1a360a0b0f8d82b6cb79e0a7d043e831f4bdc24a9b0548820c43d020c0504f885a8475661fb133c756f3e1002088925c7839441aa21e8104b88eacc11e255cf0ba482854aea555cf84e98374c15ca0cd5070a97c12d39f0801060085b74bbf2310f041d82dec19f60c47069382b9c102e7c4f20278352c1696174b0ff98302c1c161f0b0425822ac14161f1b3ea79a524971e0dfd07288354410621e8106bc82d0412e20e191d5985ce411e209fb06ed8276c130e172706a082ef43eb20a93159b8334c1b8a0cd505729334afa9f0801044482b742dba17bd053e831f4bdc24a9b0548820c43d020c0504f8836647566)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad618b6e827ec2ff60ddb051d85c9c3ece0cd30549b1586177a1ea31beb7e5862dba08b5064c834e413f617fb0ffd8376c1476093b0b9387d9c3e8e0cd3068682a4c7b09fe61953d85da4c2adde618b6e87ffc1aa60ded04618383c2fa20c850bb49b3dc99528461046a831541caa4e3705f08e26c13b60bdb0fed838ec1bb617db041d824ec13f60d67053d8361c15ce0ca73a34b9184daae1f250457998941126404706698248c4919e46186ac8b334e7be6fcac230c7ffd0b420be11c4d82034141a09db05ed87f6c18760e3b06ed85f6c10760a3b049d8281c3f0e08c70bd38359c13ce0dbb06838361c3d8e0c2705bd8301c15ce08870653880ede7420c2f1bee87e5482fe0b8506ac908348b55f3a186e987ffc2f461f7936ab87c94115e5ba52023b36842dca9da1865985c8c18a62d4ce6d0c222419aa0a15070a85d2412ba0bd1184782e343e9985a18fff9261de5421f7936ab85c54192a1f252782822bc2d9a5df937c59cd0c621e083b06238205ddd420cd5500094323dd4308890b6e8374c3f2a0ae50b7285d2419660e5d062987dcc19a61ea3054983514148a200f05de85fc4d2ce461af950c22241ba61fff06178db9c10760b7b06038311c15cec4a10f92822bc5e360c15045c8335415ca16e50ba4832cc18a67258e250c305419aa0e65262c6e2863ffe1f7504d2bc284f4ea0c2f0b82ad883e1430b055b106c287d4429221505082bbdc441a0a1da9087dd417e609ed479085c3de8820b050b8282694b5398f21856e8274c134adb210b618370c11be09dd0feea1c042e0a8f00ed90e0c852642c0013bc582c142e0a33153d3a958d43f9d93218fcf958d4662ac32186429b3db064316dd06e985a55e8826cf706f182f8c3fc61f9f1a7a994436a431f057a2087fb43d3de5218b6e87ffc197a0cc3056b8307c19be0b5f06428343d80021fed054f7c4875442a121060f8337d98420d0ed090ff8858243178f0b67a5083fc43ee210f5b833dd98420836f710c7ffd4c42175f0bf7b308454f5b6218fba85f34d9c20a85333a69887b442ea2171108338d9842170eed10c2f5d44420916f510c247dc441aa218fff83844182e0b170fab82b5d24430dd77110c3215e881a2218fffb308410ae1eb70bc7837bc2fde0c1f048fbd08398430aa5721063086190abf40fa10c32152101b42184428310cd9ed94218642a8f03c8431f05056e8274c3ffea3c15810bc084198616c306e185b5c16eef6c0f810f4084d9edb021852fafd03a0431fff5010bff041ceda0218fffaff0416beffc185f9b0f037f830dd30fffb0f0417e609f30b7987d7c11ae0e6f0ff7832cc15ce083b0fedb4f04662a1f1b044d8382c2e16174b0585893447ca217cd4ea074f063ffe57631c4d8227b47831f4f2e7e70f06180208890fffa73042d9acec104a0826c41b620bb10bd8829241c920949073b82ddc2eee0af706c085e24d9ee168304b1b8904176e63630730830442ed29641072aac9043e4ad241059b820ec3d760ac7057382f9cddd5cec1de60afd058d81f6c185b78287c11be09dd0feea3c041abdc6c18600822243ffecac105208352411ae17d7385172b063ffe92c10faf87fbc2f9acd40c960c5b741ba6f44106f182f8c2e666610de60c7b5c2f9a45face60c5b741ba61fff6060832f4157a0cc30f99822cc3dae177705af9b3dc2d0698c1600082a7b31830c2d5060830042eaa7303041d87f6c17f60b471c4d9398341837fc13de4703077e8217690be8b3d037e831fff0bab831dc10be095f7a2073d063ffee741062b826dc3fde0b1f5c4079d061ba61fff45a085ccc2fae0af70faf8900c2ece083b04169de431683ed410f70a750415ba09d30b618370c2dae0b7705b7827743fbab700cea0dbe44d9eded41e2a0a55059a831fff046b839bcaec64425044f655061112b88106a49438b8a830c01044487ffc1b620bb10bd8829241c920e7705bb82edcd9ee5f1131b185a0c1cc2b2410f92b4904166e083b0616af6043d760ac7057382f9d2c8217552e226590764821f25692082cdc1076bd810f5d82b1c15ce0be72e2295d7410aa1fd916456c906fb2e764ae920c7c94410e0b36f120ccc543e36089b070585c2c2e960b0b041b8f94449a28c40e620c5f35f4018c418be698523e883b98105ab821dc149e0def05f78317c1cbe6cf72f1b8354c2f06098306218cc541636171b0f8d8226c17e609a50ff98302c1c16170b04258232c12d60beb042d85b6c15161ecb0fe58206c1a360a5b0ba58336c16163e250be68283c7ca224d15ac0bf6041c4e0d2706ed820ec13b6172705fd85d9ca8928000fec0c20b4f605bd818b6e8389c1a4e0ddb041d85c9c2ece742915ef6d6063eda09ed228190754133e6bf50b8a83255f401b981f4c087a3c171e4e76f4c0c2b7413a6b881069e82b8c2dc61ee30fe98275c3eee0cef068f82f4d0902169f05f982c3c134a082d0be885f343dc217692484aaa0475820b7b041d8229c2dda3e41514097ed42f3daa81f14085e7c13da4d49066e82874106a2b2cf140c2bb54503dc8105c5bb2041c160b6b17c7772062e620b91135a7b20613160d8b05c587fcc18160e0b0bf987dac3fd60aeb05b59213309031fed34c182c3b710308010f84a420419020d1104cb87e5c19ae63b52b3b8295b21030add04e9bec04127a16c306e1825dc16de0a1f04ee87f74121e8f01db809fd2c193db7018fba85f342ed21ee143809fc24b4918701a38196633f603088906e9a740410ca0c650f9b826bc1b5e6cf70b4182fddba0209a505f9a00042dd21e85283283353ba0342170bd767406edfe1f753fffba4042fee6cf7198a82c6c3e36089b0ff98382c2e16098b0ba582c2c2f9a4d60f480c200415bac001056a85b543daa09d521fb8210c17e609a55f0087b85bc01be018fb6a1803bc03301d0bb485bd41ad60b6b06058382c2fd60b8b0b988c56c64ea09ed4300c20b48545fa01840087c2518023ab36100825c414e20a590f40836242f6a16f50f50822b44369c201840087c247566) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x9c518fb696bf3d8a31f752b3b6b147e2421f6d5a2882c5d8241b4518600822243ffe839104208384416920857046b85b5c3dae0bd7377187fb41caeb42106a985e0c13063315058d85c6c3e36089b04f687fcc18160e0b0b858245c1aae084b0465825ac17d6085b0b6d82a2c3d961fcb040d8346c14b6174b066d82c2cac6a24d122818f8947ca21715064a87c95988183918fffa1644182e1eb7073b82ddc19ee1fed05db827b4106e1fb76190b8904662a16952b1a6164773220a5f46106e6463ffec9910ff78387c163ee220e4c8c7ffdca4291910671b88842ebd91918fffac2841abe1f5f0fab839bc2fde1fff0f6cae284113e09a56f3082c143eaa0855052a85a14150a6cf7061785a0dfcc21e9504ca85c54192a0dd30fff85e8c1bda17ed06cf8383c3e4a17250457a1244713609db0fed838ec1bb6083b049d9011c154e17a706b382b9c194e87114ed0612461ba660df041d82dec158e09c704138289c10ce0e67057382f9c102ea6e10fe6b2c4413b60bdb071d8376c2fb6093b05538359c1b4e0ca74388832cc18a6df61046c839d5b7c187118b6e8224c19a60e5305de82a643e6ab410e588c22242dba0dd30bd1a2044196608934d088394c17469e115488825d5d2220bbd0b938376c128e0d0d4288839cc1b1a174d046687ea412b98511844482274131a174904e882333d223092320b36a446180216dd06a08a63c1a7209fb06fd8376c2fb61727054385a9c177a092310e667846180216dd05ec87d64178a0d410ba2822d4190e1e8706ed828ec2e4e1ea705de8248c8b0d9a11860085b7419a60d6705b387d9c1bb617db051d8261c2e4e0a870b5385d1da8220bd90fac82364198a0d4105de828856823092304fe75046180208897cb0834941a8217f104ba85d2412ba0d0d044e98b841b1a0e72c408c30042dba0dd307198314d37c2f96106a0825d55ac20d39054cb5f84841a0e4506698359c1bb6172762b075f862dba0d870bc385f6c14761f2705d382ef5b7c31ea3054166f8610020c010b6e8274c17b21f59046c83504168208b544f082a4c177a172706ed834ed8bc2a5e105198d64419b61ff307058262c10960a0b64f0697861446f0e0e2f0c20042db61edb0ff98302c2fe60d8b0625b2786ad361e80c4f0c3004111216dd06698359c16ce1f6706ed85f6c14761727054385d1c177a0cc506868c99410421749064e87e341cbabf60d370c30042dba09d306e98ba443ec20961060485fcc10160a0b058587fcc18160e0b0b85834ac1b3616db0f658336c11361fcd33fc832cc18a60a330511add843eb208d96fb083504116af0e106698359c1bb6172705de85ef44142724f0bb17c3862f460813054987ecc2e46695b050e85e341a9abf6185a687dcbbec316dd04ed838ec1bb6093b06b38329c5c99b761f5b08276c17b60ddb0bed827ec1ace0d87069c8334c1c8a420cf5b0c300413a60c5305198288df2c20d4104baab5841a720e1906bc87f4414620d913cfc9f6847401) (ReplayFast.packedGroup 3 0x3ffea8d104f485c5c1c6e168f28bb6a3463e121fff4068832c43d120a17051b829dc1aee08f77110603463e1209d30fffab1441b4a1e9706cb822dc131e16af0f57831bc14de096f06b787dbc11de0a890b4485f4dd8a20baf06a982fcc3e0aa1510bc18260c662a09a5058d85c6c11361ff3060585c2c1316084b05f58286c10b6081b068d8296c161608010fff85f3473429c5106fb85da484924d890b9885c943e4a0b93058996bf413da26350fd768546134a17d10be69c92578a20c55072a85d547582291906fb825ec16f61f7b06ed820ec127609fb06b38229c3dce16ed1f2097ed43f5e2dd504b585dac3fe60d0b0bf98392cb3321f2504979f4bc621dbc51ce289ce2cbb41))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 63 ||| pos 76 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 63 ||| pos 76 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 63 ||| pos 76 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 124)) (b8 : f 8 = true) (b22 : f 22 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b63 : f 63 = false) (b76 : f 76 = false) (b84 : f 84 = true) (b91 : f 91 = true) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 45, 65, 85, 90, 113, 126, 152, 169, 183, 193, 205, 207, 249] := by
    by_contra hno
    have : (neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 63 ||| pos 76 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 126 ||| 2 ^ 152 ||| 2 ^ 169 ||| 2 ^ 183 ||| 2 ^ 193 ||| 2 ^ 205 ||| 2 ^ 207 ||| 2 ^ 249).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h126 : (2 ^ 126 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h183 : (2 ^ 183 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h205 : (2 ^ 205 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h45, h65, h85, h90, h113, h126, h152, h169, h183, h193, h205, h207, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 126/2=63 by decide, show 126%2=0 by decide] at ek; simp [b63] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 183/2=91 by decide, show 183%2=1 by decide] at ek; simp [b91] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
theorem Packed33Bank.L0Proof : Packed33Bank.R0.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b63 : CertH5.Sinz.extAssign p w 63 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (63 : Nat) = CertH5.slot 62 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (62, true, false) (by decide)).mp ⟨i, (coord (q i) 62 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b91 : CertH5.Sinz.extAssign p w 91 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (91 : Nat) = CertH5.slot 26 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b42 b45 b56 b63 b76 b84 b91 b96 b102 b103 b124


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xcec1ffd07fe81ff06ff608ac00ad05fe0796e1b2c03fd059680cb074b60d2c052d0efe0096f0f160316837f43458145b01160e16830b010b702fe0cfe800b07f360fcc09fd03e60de6f82f300f343b9a0dcc05cd8273007343d981d9b807f07bf40d98359b05660166873303337813302334019a1f4c0f4d86d302d3406983a9b83530153412981dfb037e072686bf02937e1c4c0afd06268113001360f8c078d017e0dc6e1cfc0cfd01c6876303636058c098d00c60f46f0746034686a341518051b0e46027e8323012370446004687c303c36070c1b0d05860186f87430343411fa050c090d8043078341c180c1b8683028340418381b06060206803f02037800307fd43efa0f7c07f586fd02fd43be81beb817d067d413e803eb0f7a077a86bd02bd7f017a0e7a833d409e811eb007a0fba83dd01df70dbe05ba80dd43ae81aeb02ba04ba82df00df7879d039d40cea0a740275871d031d408e810eb801d07ed41f680f6b0dda01da876d036d7c0b68136a01b50f5a035ac1568056a1cb40cb5c0968116a00b41f3583cd01cd43668166bc06683a6a0d35029a049ac02683c6a0e341d7dc1af80afa1c340fd5825f06f5402f81babf02ea04ea807543da81dab036a0d6a82b5079f7026a046a803541cf80cfb0d3e07aa81d506d5782d500d543aaa0d54095587950195434a814ab8095029f418a808ab042a0fca83e501e57c3728172a03950eca06cac0b28132a027c0195c38f83d2a0e94069586a502a540528392bc112818fa00950f8a023ec1e280e2a1b140b15c06281a2a091401158785018543428142bfc382810fa0815000a003ec1fc80fca1be40be5c07c83bca0de502f204f2c03c83dca1fbc0fbde07bc0ee5037286b902b9602e41ce506720ddee04e408e5007207b2c0ec816ca0bbc0365f0eb206b280ef40ac812cb00b20ede879903997033206de86990299602641c6506320232f043202de87e941f48137b00de03d286e907af705d20ed2836903af606bc1abd0f520752fc0d48354a0aa501520e52c1948094a08a400a5c3e48157a02bd0e5e065ec1e48097a07241b25e0b2408bd005e80c907cf60d240525079e0492e073c01250f120d9ec16781c4a06241a25f05120112870941848084b0412019e87f103f170e9e03e2834f06f160bc403c50ee206e2f02e204e2807143d881d8b0362029e824f06b170562016287310331604c408c5009e0062fe1f440f4503a286d102d1603441d4506a202a2e094401450f2283910691602440c4502220422f00220fc281e143708170b01c206c281610261700c20f4283a101a161a840a8501420382f86c102c14060a050409058081070143c781c7b818f068f41478047b0e1e061e86fe02fe780fe010f4107a003c1fdd83f701f741bf035f382be06f7405f017bb0e7c067c813e02de7e03781d7906bc815e025e601781e7901ee073ce06781a790eee053cc04f038f20ddc0c79e087800790fdc83ee01ee61bb80bb901dc0edce05dc09b900dc0f5cc1d700d720ab802b9f0e5c025c822e43e700e73019c029c8277004e70f1c071c818e068e60a3802390e1c061cf021c001c807741fb00fb30f6e076e81b706f6705ec01ec87760376605d809d900ec0f6cff83b601b6409b208d81add803602b743eb01eb381d602d6406b21d580d59869600b7439b804b3c19b818b204dd022c002cc3f300f321b980b99c07303b320d9805998266006643d301d33e06981a99054c82370326604980899004c0f8ce0f1807190e8c048cc02303c3200dc0e19e06181a190fae8286008661c180f5d03ae0daee0b5c0fe903f401aec3ab817d20d5c1de9f8157037a40bd2095c09e9807a07ba41dd00dd38057079741cba065c1a5d80ba073a419d009d3c11d001d21f6907b40db4c14b816d2025c0369c3ad00ad201681e69839a019a434d004d3e1c680c690234801a03ea61c5c03a9062e022ee1da801a9042e0554c3950195204a808a9e1f280f290394801706ca60b281f9d07ce0194e1d28052904940094c3c500c5202280c29fc08500f3a1b9d04140014c3f901f9207c81bc9c07903b920dc904e400e4c17383d920ec806c9e1ac80ac9016487320332604c81f4901ce07a4e07481b4905a40ecec06903a920d480549f04a400a4879241c900c930d2406ce8092016770e24062481120212600481f8904ce07c4f03c40dc482e2407103b1306c402c482620067700c40f4483a201a261a881e9d05440144fc391019120e9d02440444c01103e120f080709c3610161203090e840284c12100c121a080a09e0208069d040486a7000260a9c1ff1014e07f8e1c9c07f1064e0df8c17e01be205f0049df044e004e86bc415e03e3b0e780678803c07dc701b8078e81c7075c61b1c0d71058e02b8f04b800b8879c40ce034e305380e38831c011c70438003887ec03ec607b01bb105d801d8ff0ed806d8826c403603d630758018e81ac06ac70e8e055880ac43960196302580458802c07cc783cc01cc436620b300331874c034c40a601263804c078c41c600c630d180518808c070c7c1a38086208310fe807e8c0fa037a20bd01dd1c1ba00ba209d001d187b4014741da00da3c15a005a21cd106680268c11a03ea2091c0f51c0ea036a2011c1e1d82d400d443aa01aa3f02a804a8805443ca01c3b0728032886940294701280e288314400a01f230dc805c880e40764783640164413220190069180a4072440920012387c403c440e20362305880188818701447c12201c221a1d03080d08c142004221c100c11c0820143a001007e183780178413c003c3c04380dc21ae105700170c39c019c204e008e1c383801c21f600f61830701d84083836c3f820702d8406c21d600d6181580258402c03cc38007039843fda0fec066181fb0698437d814c3c04c038c20c6102300430c00c007421da00da1c03403d420ea01aa182a800a8439401943e04a008a1005087c803c861b2003210e900690e0520092100900f10c1c400c420bec1a21e03ec0a2101108708030860420082100100fe0e03c01dc106e002e0c138003821ec01ac1f877b07304198204c008c18030037b43e801e8381d006d040bd8168301a00ea08350027b780500190403da1a400a41809007104188008838210001043dd81ddb0fc007c081e002e07c3b000b0206ed04c000c0c3d001d0206801a81c150035da02800aed87200320409003603c06000a0202ed04800080c3c001c0206001a01c140004021c000c018100073b410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xed292e4c37cc147539c9876e820f253930d8915188292243930d0d1bd082f8a5d93178b04c44db2619ca0e289364c274c6e822ac99c90820ca65930b730bed48b261a760cbb05b9837cc3f16178b11a44a32610020d8904c0832c415620849078782a3c5ae12b4993688cf4446933ed104c44f5261c7a0afd067e895261da634e105f14a52616e60d3b0bd683b4a7c93348119f04b9261b1209d3118888f841a1a0f2905f587fac10360b73067983bcc16d60b0b0675820ec11760f3106f182f8c15a6087904aa83194138a17f9050a4962616320a209cc4cfc8416da31898bbd8359a431309b50bc04fa2613e236889744c314c15a5368986f88314a4d130d13077e4ea261cb62a8985b983a2a65130d3b1e0848a2610020aa104d087fe269130ca104024922619d60cf3079d8938261130b650524482261ba60f070743839ec15f60b9706cb8b00418663d09852e826ca5a1308b30fd64d4261316093b059d8322415a60af107788314a5c13176504194d82613a61f8b052582dcc1be60d3b06dd83b4c1a6608329204c2f2410d938099a7083b4a50130d8904258272c14920db1050c4dfc65802083493f8c2aec4fa13bf186c483054192a0a490764832ca5be30ea31178897c61c7a09d3056983b4c11060c05055583aac16e61f731a3883aec51a122f184e9834ec1e760b73067982aec107630f18571883c6124608329fb8c274c1ae608f305b9833cc1a76347104dd8e3427ae30b7306b94b5c677a20a889ab8c38f474e20d030569834ec19760b7306f987e2c2f1632709d38c9b4467a232719f6883a2244e308a904aa4f1c62f020cf105244d1c61c7a17db069d82b8c1a060ad29038c38f413a63db105718340c15a60833069d88ec616e60aba9ed8c274c796217da9ad8c3ca4140925b18bc083bc413620a4898d8cf2c417d521b184e98fac611e60cf304dd820ca4d630a4b1d58c20cc1be60dba9958c26241d163cb185b98ea425963098b1a58c7dcc2fe524b18400836241c7a087d072d8356c1eb60b730679837cc1d160c4b04f98fb4456a2353187448262472630bb117e88292262630d3b1270484c61da608fd043e4b8c67d2209d29b18c2dcc155526318fb983aec10652a31871e8274c3f160c4b052582dcc19e60df3069d8356c1b7631909fe8c344c10f92fd186788df463f62178093e8c384c10653bd195c883a8c67a309d307458362c2f160b730679837cc1576083b065d893427da30d89063487ea4149126d184e987e2c14960b7306f985f6c1a760dbb1268c2b8c71a30ed31468c38cc106530d186c48274c15920ec904198284c75413b5185d88262256a308010470837842f013d51871e8274c1ae608f304f982dcc19e60df3069d826ec1eb631909328cfa4410f93a5185c48374c174e17a7073d835ec1e0e1787064b82b9c65022c01041e8397414ba0f4914e0830ca57230e3d04e983a2c2f160b7306f98396c15760cbb18c8c21f41da63e918509820ca5d230c4b1b48c33cc1ab5269184e98ea46157608329548c25541b160cf306754f246127a3a2105d18dd8249230b7306798396c1576083b19604fc46127a080d053082e0c17993b1184008258419c217809188c39a4145a17e107448343472230b8b07798206a62230b3f043b82ffc2ede0b5f04ff8363c177e25e10bf74884610fa3c11868983b4a58230a910bc04d0462f3a0e1306594e0461e460c990fbc4c046127a0d3906c1820e25fc308010479820ac6d82178095f0c5e742f9133e185d88292247c30a2d0bf08ed8446c20d0c92f0c28b463c139e1872d821f253c30cad04b64c7865f02364116a08bb861216088b05b9837cc1cb60abb051d8cb0279c30b73072d4b38615c634e195d083cea49c30e1307694e386100208f306c585e041be20a8897b0c26142fdd37618bc187eca4ec30cf306c54ed861cd217e1051682cc246c31feb067982c2a5ac30b3b0fb982a6a4ac30a3d052e8ce8252c30dd3078383a1c1cf60afb07938339c1b2e0835051e830f414ba32a09630c2e241b5222a1041a82974154e0a3d057d8279a5f43090d1bd0c20ec19e61fea9dd0c3b7417512ba18679820ea67430add061948e8617120dd306438329c1dce0e971f9083d24187a0da904ee820d41d660c329d50c308c19652aa18be083102654317b3061948a8617120dd304ee836a418660835064b839ec1e4d20a184ee830ca7e430ee7074b8b0041479272186c4827241b920cb29990c3164100923218ff282c9417892d2184e98bd0417c52521936085e9a72430d5b0679826ea624326c106c3484863faa2c010bee8325c4c430e7b06734e88615ba0ba305e64c88613a60dd3065182f3468430833056e828cc18652821871e8274c1ae62bc11b204bf061c7a09d30fc58be0457830b7305e185f0c72013dc1875d8cb025b830e3d043e82bd45e02095a94e0c2254175131c184008d0041b113ec1840082d84760136c184cc83b624d830d7b05734eb061cf60a7b06204cb061c7a09d31c6085f0c6e82208104194e3061c7a09d307718378c17862f418639820ca6e830e3d04e985f0c7d012b418400838f43ed208e90ffc4b50610020d89142085e0416a20b6105988d20414d20a489b20c38f413a60d730479827cc16e60cf306f985f6c13760f5b1cc04a1061b120ee11c408d20414912f81871e8274c3f160c4b052582dcc19e60df30bed8356c1b7639818419831cc41020de31f40c3a8c10f92e81876e83d226d030c3d051e8ea061dba0e5d07a44ca061712096906b483d2259030a9107984d20610d208d105984e20614d20c9107984c20658020c3c9040c31cc18460be29780c7dcc1bd537018770836d41a193b01877085e0256030b7306cd4cc063ee61fda9180c39ec1e0d3d01843e85e041eb60df304f94e4062fb60ee29480c35941a4a09549080c32143ff13e01849185d941af1360185ac831024c030e3d070283a8c10fa0a2306bc4f006150a0c789600c90041ba53401940085e0248030e7304b9830ca500308f306798312c1491) (ReplayFast.packedGroup 6 0x2755871e83434121a0eb511aac7dd410f93d55871e82d0c1c86087c92aac20041cb60f5b05b9837cc121609f31b2ac2cc41e620b5116084a9561aa20a48992ac242c11160b7306f982aec14762d209c2ac3004127a0ae90774820e27f2b0b730fc54be5665921f8a9bcac34c416e6090a9dcac3d0c10f92b95867883a22672b0add041e48e561d2e0c3307738d2926b2b0c01049e82ba41bd208c498cac25746741219597a08274a7d2b0abb04dd82dcc19e617cb17f085fa413b12295873d8211a792b0e5904824b25619e217809a4ac2ec4492b0ef105244e2561de60b8a944ac37c43f6231c0904ac5dd42f013f1584e9820cc12462914938ac362415760dbb05b9837cc1c960a4b05248fb44176217c8948ac384c657131158bbd8269a422b0dd3078383a1c1cf60afb07938339c1b2e0835061e82b9411ba0c32920ac95841879381584e985f6c3fb60b730fb982aec2f7627e584198ef9612463b6495f2c2dcc19e60abb041d8b796106635e5849182f8a4bcb0afb0ff34e79619b2080d05304c79619260b2304d94fb9617120c870fc38ee841e913ae5841a83454186532e586e9838a4107a0de519d04d3961532097505104e39613a617db0fed82dcc3ee60abb0bdd820cc76cb0dd305198384c2eca0c33065982b741b3a083c9cb2c2574186529659b18834aa62cb0efd1e588236a7ccb0adb06bc833cc1e5526659ac2838f274cb0d890534821a414912265858c8eb0278cb0a5d06194b1966f4a08009a32c20041c7a09d305558396c10fa37410fe18de9669120a0493d2c38f413a60bc30be182b8a474b081904ec4f69616ba09ec96d2c5f9c12f935a597d082f8a4b4b0d3918088270c12f931a5844e83bd43fda0b670bb3839ec1af60ce7054b8c202454b085d191c4f2961cd238a49652c3b0c12f934a5856e830f2494b0e7b064b4e29610020e3d1392824041e020cbd04de891e24e4b0e3d04e98c7146f8a2225156285f0c3f860b3d055e82b8c5a0a17db041d82dcc19e60d8b074482624136225f89112c20041b120b11078883adc1c020b01180c891e41d462ce112f84df1610020d89071e8274c17862ac5058883c441c020b01180c8b7c448f131c58400838f4146a0d010440822f41d7a21589562c362477a20e8904c48f91413620db1066482b2460322d0507518cd145832274585b98ed1613a62b45855d883c2668b3471057182dcc3fb6083b0fb9833cc13962fe1050c889127c8b09d317428c614708a235904198384c6df12245872d8dd04588b0d7905718911666020b2a9c22c20041b120e3d0bb28d82440e221b105248eba415e20ef10bc083b0456d235859364821f415c632c9072d4c6161b7209d311ac883c25d0b35051a4288d64790a0b7312fc8308c4d213c8584e9834ec71a134858400838f413a60f33134882dcc1a760ed3047e89b243f622d051fb8897c47a0b08a10bc04b41651f230589a82c20041b120e3d1ffc8d82414920cf1057883bc4680a0b7306b9897e42f020d3d07608a3a2680b09d3069d8d1c415a60ed306998b5a27ff309d311ac820cc6df20a1312fc82dcc3ed6347104aa8d7e6182a29c892fcc36243f160aab072d829246e820c151ad84dbe61da60d3b059d83cec16e61f73067987e2c2f760ceb1df88255251f30801071e8274c1e02088110bc82f0c2f860ae30bed820ec16e60cf3071d8362c1e760e891f4482b4a42f30e3d043e8ef441cb6095b074482dcc3ee60df104f8834ec12762e88923cc20041c7a20b9051a8f6e410020e3d054083adc10fa3bd1072d8a52413113db98400838f460b21f69047487ebc77b209d305d888b2413120ed3074582dcc4fe132b984e983b4c1a760b3b05b987dcc157617bb185cc32cc106520b98400836241c7a21590bb487da411d20f570fd78ef647fb23e3905b983a2c1a56098906648f0027c7309d3055d820cc1c260ed305d888b2264730c9d0fda891a2787308270613839ec1af60f07064b8229c650237f09fecc362413a60ac90fb28cac277b30d891b6c83b4c1a760cbb05b9837cc3f160aab0bc5829241d120c15079487fe26db309d307098ad64192a3cb106c48274c1d160e89041983aec1b761f7306f983aac14961ff907948292276b32f1905244ad6613a6083311acc362415760dbb05b9837cc3ed60a4b134c4c566182a0a4890acc20041c7a09d3142c83a041d6e087d072d8356c16e60cf3069d826ec70b327d107694a1667b3230598400838f413a6178106b98f54416e60bc30be185f6c15c53d998400838f413a60d350bef8dc646d320e131e588b0625d330d8b1da84da661c262a98934cc2924182a0954954cc362413a60833055d836ec16e60df30745834ec14960e89190c82b4a5e330f2904984dc661b1209d30769834ec16760f3b116482dcc3ee60cf30fc582aec15360ceb05d882924182a095504198a8665a1209d2990cc292415e23c1987788b5a258330e8b1da84d0663f6a085d1ed44e066100228210bc04c0661c7a0d3d059e83cf4117a0cbd14648ae441d12098918b4837c413e23ae919b483b4c1a760b3b05b987dcc157617bb18684eba610020b0106788a72245d30a7b05bd839ec2ef60ce7074b8c20251d32b91074482624136229c9057883bc414462b6995348cda6142639a905698b5a613a60833062983aec3ee6093a98b4ca0a46e51216987838321c1cf6177b04b38399c53c12a69840083b4c43520cbb0560837cc5d91246997d48ca047e42177b07338359c47512fa987838321c1cf6177b04b38399c47530cad06b64f6a616da398904b388c04650139a9869d82dcc15762e3090d4c3b4c1dfa0b3b0fb98336a4d53093d0fda8217442420bdd067383b9c1cf6177b05b38379c134e1fed04be83a0c1719372984008362413a60e691b148219418ca09550fb5833ac16e60cf306b98362c2f022e298fd8826226c53080106c48ae447aa20e8904c485e041e8209b114e483ca44f9128298400836241a220b110624839a44f930931048582c2c16e60cf3055d83cec5c62)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e1c92c1c300417120e15041a8820c1e4e0b19073d829ec1e0e0d470763831041e920f3904e882564120938838472838641c2a2083841a8329c2ef60a47072c820e276070d89069d88b2416e60db115264b40e16e61f730fb585dac5479290385c4824a41e92309d07838221c150e0e870be7839ec1af608fb057d83c9c11ce0ce704e383d1c1b2e0e15041a832e41e7233fd15fec96f4105d33fd86e982b94186625fd042e8ce524bfb0a9d06e9839941aaa0ae50619823747ada083d06f18367419463f15058282aec12a224fd85b98242c166128fd860082e247ada25bd06f182f8c105e0ca31b0e824a41e92309d07838221c190e0a870be7839ec1af6177b047d838541e4e09c705bd8d1f41e8e0b19142e8310268fb207d049e491f65f7a17cf1c1e8f29260fb27151f8a481f6148e17e712d24bef611f237bd8734828b4105a08af044e82abc1c2a3d6d139e8a6f24b7b0b1304388b672537b0b89179e824a41de20f490783839ec1e4e083507328a2f416e60ddb055d892f613a60da318784a2f61d160d2b0744838c418f12f3d86c48d4f41491273d84e987e2c14960b7306f9834ec1b7638589a9ec2d9413220c791e6e834ac16560bf105b987dcc16d608eb151ec285412a9323d8442826142f9e3ca51c1e8c2747eb9383d8718828c457b9303d8fd9830ca407b0f070743839ec15f60ce706cb8c37257bb09d31f6e87fe4192a0c79069582cac73bb0b730fb982aec167638589f6ec274c15560eab05b987dcc1a560ebb1f00820ca79bb0b6505d8831e4191238dd85958a3763ee6098a986ec90541ba520dd84f2830ca7ebb0d8915ae8292416ca201d170e4ad7613a61f8b144e82dcc5abb17db069d82f8c1c660ed294aec3a5c72ca3f2090aec36242fca209d1e8e829224cbb0b89053d82dec1cf6177b07938fc8468bb0a29041a4917671a20be29c2ec39641a09285d8600820d411ca0f390582821841a09279d841a8ee7615ca0c3295cec244c793a259d07694f676653a319c96cec3b4c1a8a259d859d87dcc18d5299d8fd082412633b09d307698f5b41e760be3067983ccc19d60954994ec2a547ada35e49e4ec329412260d650722492761556389d846888402513b26b104e94c276182a209d84e9823443ff20aab075582dcc3ee617db075d8b7927a3b09d30fc58292c16e60df30bed836ec5bc9211d848e822ba7c3b0e65100e4b87617c6361d86c48274c12460833055d836ec16e60df306958292c1492099105b2831e2403b0d890bed87f6c16e61f730fc582cac149209911e004f7b613a61fd3075b83c3c4f4a083b1476833cc1dc209b50ff5834324ddb0b131d76c259412892aed8681821f265db0801069d83cec11760b73067983bcc64d928ed840085f6c10760a3b05b9833cc1be60d730fc587fac1116346c9eb6c274c2fb6083b05b9833cc15760f3b1c2c485b674ca0b309f36c374c194e0ee7041a83acc10792a6d87108310264db0d730fc582c2c1036346d8bc08fb0474ca090d055082cc240db08a307a64feb610020d89071e85da419d209770517820bc194a0b130769834ec16760b730fb987e2c18d60a490538835124d5b0d3b124883cea555b0c3d041a8279c15f60aa69656c5e4c1dd934ad849e85e3413060c4c9456c2344149130ad9fb88f542415b0b790714838643ee1372d85c482464107208470623839ec1af60f0706a38331c1e9208b90fc882de2425b0b8906e982dec45d2177b046e8321c1d2e3f211cb283d22585b0d8904e98219416be282d853982552605b0b8905bd85dec190e0e97192683d22779b080106b082b842f0123cd8400836241ae61f8b12e6ca9542f0139cd9b2a82002539b0af1040a83712439b0a2d046f4fb3612460a789766c20041ae617810bcc827c47f1932cd87988264449a93ccd84dd88652599b0a490468824c2499b0d73047982dcc19e61f6b04dd8bd3612aa374d97048274a4e9b090b078582dcc1de60abb05758865412a9354d85118e7824a9b08010bc082164629b17730fb982f2a7c9b08c907a44b9361bf21fe9053c499361ae60b7306054a9363f160a489926c374c45d231951f904b136100209f1057885e0463820d730634882327f1b0dab073582e141b89278d8bcc85e02771b09d306b9823cc16e60cf30fb58312c13763ed110ca885d2631b09f30bc0486361002095b05ad83d6c3ee60ef306f9825ac3f5609f31a464b236761a08009a46c5e04170a09f106e24a2361cb636751046c2dcc58313f0d84c8829225e1b1f7304a54dc361312389506154ec361ae634650bc04cc365a1a0ed89186c2e643fd2087c9686c20041c7a0d991b60821f4474a17809086c3004127a0e2904c38361c170e0e7b06bd85dec14f60de70623827ec7d6a0c409406c36241cb6095b06ad8d9d416e61f73067982a5412160e8b06658312c14920ef104688222412620ea90758822441aba3ab4937acddd4551220f4957ac20f419ce0e7b06038219c192e17d119104e3d610fa37410fcc8381241eb0e8904c483bc45129377586c48274c3f160abb05248fb44432a0ef1060a83a2472eb0d8b0679833ac42eb2e0904aa4f9d61c7a09431dca4d9d61b120e5b06ad82dcc19e60e8b06258a6d258eb0f5b043e4d1d613a60e5b06ad82dcc19e617db04dd883c45a4137b5871e8274c178617c304f14ced61c7a3d5510ca83434121a0be3067e88d52536b0a491f6883bc41d113eb59a7282c646d6b097d07ac838e2756b083d1890838a2656b0e8b115acf3847aa93cb5840087ffc1d220cc107a087e741cd930b58400836241c7a0e69121a82dcc12160e8b05f585f6c76c20f3106868243415420cc10bc08c70413e60f290668837cc1d120f5b042a89d541d6a0de305818b702486b0d89071e835cc3f160e5b055d82924432a3ed505858222c64aa0cf306f987fac14760d0d04868378c63ab0cfd0581821f27dab080106c48ed841e620d51079485e0419820f4106868e444111124d5859883cc469020b5105488c7027eab090b192a82dcc5689) (ReplayFast.packedGroup 6 0x9d297cdc38f413a60b030681824341066081b071983bcc11760b5292cdc2aec13760b73067982fac2fb60d5b1b4dcf32c1bc5269b8400838f447d60d3d075a8e06c1a1a0a0d07908288c5c3617810720835047a360abb05b9834ac2fb60be305ca835e27a37219505f185f6c3fb60b730fb98336c1dfa0f1313484b86e1ae608f305b9833cc2fb6241a990dcfb041dc208f31476833cc48373ccd05f14e06e17d61feb05b9833cc1576083b10ca8c0ac17c53beb86c48372419920e6c91f5c38f4755638eb043e8396c1ab60f5b05b9833cc1be6090b05f58312c13e6372b04008fb041a1a09b50bc082a8442d938eb8400838f47ad60b03047a888ac66d617811db5c26d47d820d0c99b5c35cc4c5608f29eb5c20041c7a09d310d58243417d617eb0ff5888ac16e61f7306798340c15460d730fc583c6c1b360c5b055d82a6c16160833071982ccc74ca0b3107988ceac136a2b7299d5c20041b121fff11e685e042f120cc9045082d744ee521ab84e98fb0411e60cf304dd883c275570e3d139588654157609bb05b9833cc17d617db04798356c1dc6087d05818dcae7d82090c9395c38f417c617db05b9835cc1cb6087d1f60820046b4a21c9047a8862242570e3d0611833f44d960d0c9315c2dcc19e617db04dd8a0aa44570beb0ff582dcc19e60abb041d8a0ae432a0de29815cd5341c79202b9ed88ac2a7f970e3d04e9820cc6b460b73072d8b9cc10fa0ed31a70882026b970e3d055d826ec16e60cf30bed834ec1ab6213105f149b2e636209d29d65ca34416a52acb84e98308c106522cb87548292279970e3d06868c754121924cb847283864410528cb8445897241bc520cb95c583b8456960b730fc58e9945a952b4b85f585f6c6b46370115854b52e1c7a0e5b1125834343fd6081b067983bcc107608bb06f182b4c1da60d0317394892e10020e3d1ea48330410fa0f3105858222c19e60df30ff5828ec121a0b0306f14ae2e1c7a09d319768a3b41da60be306f1838cc11fa380a98c5c34ec1e760b7306798396c1576083b16458378a65170a2516858394a79170bd104824b22e1c7a09d30551820cc4102087c9845c328c3f65208b842e839d41ad92f0b84198388c17c5270b851a838d414192b0b9c058378a66173d6d05f148c2e3f460b049e85c9b042f2d2d0b86e983c541b660bb30682830f44c420ec69f05c38f41a860a43043e4982e52e60a769d05c39ec108e38549905c200445920e891d8185ec45929240b86f283d2270170e3d04e9820cc157609bb05b9833cc1a760d5b157682b4a67e70b9d065948fce1b123ed104aa87f94182a17850524836c4128921f38600834e4127208211b0049bce62ca09d29d79c274c4d920e051179c98c41d553cf386c48274c14ca17849279c36243ffe0b5d059482aa412a93f738709829b25ee70d890694889c24ee709ed0796831b256e70f4107364cdce1c7a178b19e8837cc1a060cbb05694e5ce6e1a09d894b9c20041b120cb10558832225ce70e3d04e98396c157626509539c5e9413ad32739c398200244e70dd3064b8215c6079347390968337445d1387384d885f241c8209889039c38f413a60c4b0525833cc1be60d5b06dd8994247670801071e82da43ed208e9067483d5c12ee0b2f0fd7826f440a608c905d28d34c57fa0ce505428300413a62a33131985f3c10663be3055d836ec1cc20b7306f987dac1a760a4b05698fb441b2609550bf2820d441060e59079383864163236d29319ca2747da22b589519c32544465323385b989a4244670c0106c48274c10663be3055d83aec1b760e6105b987dcc1be60d3b07558292c15a60a49065c8364c713a17cf070a8396441060835058c83c9c6da70e7b053d8351c1d8e0e27062083ce4533a0e249a69c28cc573a082f067285d941b12093d06e982a1462620b730fc582dac7da20a491244825542fca0c15041a85f3c1e4e0e59073d8351c1d8e0de7064b830cc50a60e19078c83ce412fa17a306824a14e41060e6116714814e150a3b929fc9c374c194e0e97106e820d277270ba506c48274c402617cf1e5283984588634931949832543eca0d331b0483b4c14920d3b05b989272652724e1059d87dcc16563ecc9a49c3004513a26911f6882dcc1d161f6b069d82b4c1b262ec30be688e842ef60b7b06938f04c12aa30c315ac85f94105e0bb10644823c41c4a0b59062082c6468fa24429e09c274c192a0833075d87dcc1d560a3110804804e11f22e631621839846dc63be384e9820cc15760ebb06dd82dcc3ee60df30745834ec12d60a4b05698fb447e4536e39bde8a68c6b460b730fc58fb4456c63ecc9671c93841b120f3b065d833cc1be60ceb0bc5825541d1208a907628285256c70d89069582cac16e61f7305b58262c11d60b3b0744825544b460ad29731cfa8c7b4609231fd18ef0c1cca0a79069582cac16e61f7306ed82aec3fb6082d125e4fe8e53460be3041d833cc1e760ed304e9838cc60853da38be68a68c404535a396ae8274a4b4709c5045482852534709d30799834cc4a913ea39591839941b120b8904e9820cc1b760df3052583854106a0f27073d83c1c1e92092918444fc8e1b122c19074482924539a3c189591c8c8c125a3bc29191c274c1aaa092d11d085dec2f8e0d27144e8fb4479620e8b0fb5834ec12aa0ad306c98908c1cc22dc30fc28fb0a48470d89160c83a2411520a489011c248c60853fc3852583d2412520a4893e1c292c14913bc385c48a5841e920b1516308aab25b870d3b05698364c2fc208af1a3e83d147d870e5905124bb0e2f9e3ca515ae8fb4476860e6518218248c4d222b5905b9834ac13220c789861cae744d222b5905b9836c410d60a449da1cf10c1b120b8914b083d2412522c610524830f416ca09e7182182bec12460aa71348820d416e617e50fb58255278870d2d12214b10e48fa092d1fc14910e2fc208ae9c21c2ff41d06097c9821c2f8c488a0a789fc1c39a451fa08af0bf08a40c470633839e5285f3a47073fad1c418960c7c3a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31b705984f6de1ab60f5b0679837cc189609f318dbc20041b1209910548897326d6f080106c48356c1eb60cf306f98312c13e60a491c4085e02716f1fff06674a2de1e620b3104c882a4447992f3794eb8a0da6e6f080113eb838f2766f094f1f0582f3a666f0dd5119bc5f5458020c97074b894de1cf6177b07538aa5a626f080104e9820cc15760b7304858ef5c1e620b310bc087ee417720d511b0e490de11ba0cdd12134a0de165a31871a238ad1c2ef609a713ab49f5e146a36569debc242c504d2bd7842e87ed412d923d787a68975c174e24a516004975e147a252107a64a75e568e329698ebc5f042ee121d7860087ed4171a0ef506fa8aa8445492ad793ab8cb5e127a085d0fda85e34695a0ef504be832b41bfa096c906bc24f4652e323b13ab4dd5e792e1fba93abc3004127a0c4d0426821d418ea2d5797c3825f26aaf0b8905bd88ba42ef60edd06438e25c5fb60f489b2bce95c1cd2094e9d2bc9e5c11be345704a782cfc118628569a2bc29cc167d24578bbd8e15e16f63296942bc26941e3a2e48902bc36241b920cc904364de5e11860b3e93cbc3004165a34470bbd82dec592d3d97958b82b4449fa0d1a92cbc2694118630fa94cbc2624692a0e8890cbc34b47e2e3297184b89a5e2ef63a9784d38aa5e534e347c994bcb25c1801229786918cb1a792f0cf3074d4b25e10220c1106204925e16e60eda9c4bc8e541ba528978bbd8c25e1dce34a51d8b4fc5e16f622e90bbd82b74762f33c711d04ac5e15a209a3056648c5e10020d89059883cc41d220d9112e64a45e7c0e0ed904ec820041d120989075082b042f012a17910b8c85e134a178e910bc8ecc2f1d3c1787428ab1a582f0c0117e3824f2482f0e89180b82622502f0e5917634c05e10020d8906d885ec478e137e78400836241be225b095f3c2a842f0133e796738e9943f160c4b05b9833cc17d617db06ad8b4ea43cf0e5510ca82aec13760b7306798242c11e63ec105984f39e1cc20b309673cda9c166134e794738939e43620c23170d4a39e56a233669873c2fac3fd6222b05b9833cc1cb60abb041d8b22a66cf08010686824341b6a20949ab3cb86c1c4621b09cb3c2dd47a01296785ba821f262cf080106c482a041d020d11058883124150a3467072a8beec43292c679f6d8355a68cf087706ab839a41a62090b05858222c64aa0b730679837cc1cb60ddb055d83cec14760de319608b22c714d29a7849e88b1c138617fd06264ba9e1c4608329b53c242c1616088b192a82dcc19e60df3072d87fac1476369a9c53c38f413a609a51b93821f41a063b269b93c38f41a7a0da29d93c20cc1c660f529993c36241c7a09d3043e83c0c1db217cb041582dcc19e60abb0675820cc10ca0c6504aa4a89e17c60de305118dd02784f0c3d056e83b74484f33c707a44e09e1be237d09413c39a4590130278bed8f702404f2807049c4ff1e10e20d4497e3c25641ab22ffa93e3c29b4131228dd054d4cf1e52ba0dd291e3c311417093dc7867d8979412f935c785908e0624b8f099106984e71e10020f310698824841da13ec7873483c225d8f0e1506124db1e1d7208049363c268c15a20e049563c5f844a8d32c785c882532458f0c01049e82dec148e09a70bf3825f4695a0ec3042687fd43f060c410610838e2568f0b7b117485dec190e0e9710238fc824a8f0a7710a38b91c628f08551ac34851e11121f9505444b91e1d160d8b05c582dcc19e60ef3072d820ec10362d3a9a23c321c1dce0e971f90830f4408f0b8916438374a5f0f1ff506204de1e3ffe0b5d06764ee1e12463d6d05714ce1e17ea17f504be829d418813587872a8865415762a8913054c61e17120dd306f385f9c1cf6177b06738321c1d2e3f21061e8b21e1cba0a5d105083d22710f092304bc4a21e12fa0a7514ed4821e13a61fd3075b83c3c4f4a2f951f684ac1e10020d730bc087ec42fd239729a83ced4441e92507871e82b4c1da60b931fe84841e182a0ea89f03c20041ec209e10bc04981e10020f5b1446837cc1ec209e118c64b01e183a0b1d07a74901e1cd23b1107444a01e1802093d07ac82d645ff727db04be4dfee127a0b19078c8a2ec12f933fb86f9827cc76213dfb8661897ec6bf70aa505e7497ee1c7a0cc304a183d0c179e0d8f05af827fc2ede0877063f839a417c2087d050e8a23269f70e4b0be4493ee3fe60e9906d04a3ee1006097c987dc20041c7a09d3051a838d41a3e17df046f8283417d61feb040d82dcc19e60ef3055d820ec1176245c9f3dc3a1476d632ec9b3dc24a41e91267b860e8f5b274f70801071e828d41a6a0adf040f82c4c183a363a9c3dc9e941c3e31bb05898e0227f770b91159d4beee6f2a0aba9bddc362413a60833075d836ec3ee60df306658292c459525bb8696828f273770877060e834da637709ff060e87efa7d770ef505f64baee1a460b91192a834c275770e3d04e987f8c10260f529e5dc2ffc123a09be9a5dc27fc123a0abe9c5dc7dcc1c1528bb860087dec1c8e0c41046c824e26e770e3d06de8f7b4157d2b3b869182f8c488a09789e9dc2fa458892d3b9b4d82f8a6a770d3b079d82dcc19e61f8b06758b8ea7c770c7506204b8ee74ca09549b1dc3b4c5ac20a6c9d1dc332c189622ca991dc270c5949223b8fcb8f42278770d2305c88b1126877089319f9490ee2f3a0cb29c1dc30cc74160c96981dc5dec194e0e971d724bf6e12ba0d2d1f9049f6e11320c409dedc363c14ee09a51ead8cdcc6bb52ddb85c98f56a6bb70e6913054976e12fa39db873d8379a53b70df506204c76e559209d290edc26941b1d3edb8734834c25db70825054a85f124db717e107348222255b70b2506e24cb6e1c7a08f304f9833cc1be609bb07ad8ab2c10f930db871e8274c1ae608f319b582dcc19e60d03069d826ec75953d5b9ae58ff2a5ab70e3d04e989a6c178617c318adc3b8c2fb6083b051d82dcc19e60df306b987e2c3fd6088b1a2d4b16e50b608009a2dc20047d820d0d142dce99451da0cc107984fe6e41e2) (ReplayFast.packedGroup 6 0x1f8f0742839a443fe79813ac09f604130a3b5ebec0db60414e61f6eb6c0cec44615a1f6ebac0ce1545c9e0a46b2c0cce7c2f0145818fd183412f3030e61378087dbc76be0a73167782614185e488106aa82b9419ca23a10bbd8291c1a4e1f67044b830e4191a328b05c48374c422a0f49066e830f419ce0e7b07638325c120a0c3304d48b42c3fd94881a8408a25c144d508186628d65418260eb11ee783b4ade030e11172787feaee032ee1196655c061c460d651a1d51c06189a084d3980830842ffa2d56b980c3004da020a39063083102fa030c013480824f2da03093d2c8083134109a0a39053a87e0c12f95901991d824f2d20309f514435240616f6177b1d8b88e841e2a265cbf00c38f413a60bc30be187f4c13fe0acf05398ac7af40317db041d9a80616e60cf306b98396c10563e0719865f00614f2389f050c5b006152a0aa505928201458ca0c58a200c398c6d8d78018600824f41e320b1911c75c006134a26bea800c291c2fce2ffea000c7ffc66be0cfe97ffc24e4582e0d3893ffc28cc10653bff85c48325c1b2e0e7b057d8339c1d0e0c3d1f37828f253ff0e151e4a4c7fe1d4a35fa90ffc7e3c134a1f6e977fc2b8c6dff080106c48274c2fb61fdb05b987dcc1ae61f8b055d8adfc12960a490419824241be2179d0bc085e442f912b7f86c48274c3f160abb0524820cc17620923173f82b8a62ff0a5d041e8f42c63c92e7f841d89d84428d267f86e98373c1d9e0c32993fc37cc15462c749e3fcb9dc17112c7f876c827646d820d9918df4a1fe121a336714b3481fe10020e3d0fe68c39c5c7e34e71cb382432677f09bb187848efe1e923dbf872e8a8fc1c5135bf84e983b4c4a0e0e1315644c6fe10020e3d0bf487fa47a0136bf8bb28e21a4d7f281f18568ad42557f0b730fb985f2c179634be965fc32ec442134bf852c83b62497f0bb10bce821b2517f0c151dc64c2fe11060c58905fc39644a7d3f3f86c482e241aaa091507a4823241cba0a49071483bc41d620c88929fc38541449393f86a383b1c42dd313f87ac825f2427f0add0fd182f325c7f1fcd18738d27a4c7f0edd1d1fc297410792a3f85c483974105232e49e1fc3954432a0abb04dd836ec16e60cf306f983a2c11e638e105258f3ba77bf0e5510ca82aec13760b73067983a2c2f9608f3148b4a77e18c2084c98efc3bd42fd921df9b6f83cfa7dbf3ca507774bb7e794a09ee9b6fc29cc4dbf1fb111648d37a55bf085d064e87ed41ada31891f904d37e1da60d1307098e02c569130df872d8356c16e60cf307458312c46913b5f8fb787f3c66bf0a731e5248d7e1eba21209eafc2e24147a203d113b4957e1b3a39c89cafc3d241cba36c898afc20041b12299f04c483a241762339f158385e0463820b7304f9822a42f961f6b0bed837cc12aa09d907ad85ee42eca1fe9199382b8a673f080106c483a8419e20ed905248fe542f95299f8400838f41d160b8b05b983bcc1ae60e5b061585e0413b2230d076c4b27e11660e6c9a4fc7f342eea090c9c4fc200412f208c1053c4827e1ae608f305b9833cc1d160c4b1e374ac7e10020d8905718821c2fb6083b05b9833cc1ae61f8b06c58d4c27c3f080106c483954432a0abb04dd836ec16e60cf306f983a2c11e60a4b1a984a07e10020d8918f783b4c1a760cbb116482dcc1be61fb105d8835cc3f16178b0bc0829247da22b9498f7c20041b120e1306898e02c49623f7115a489b44726235709e77cdf9c1d112cef84e988dbc1da60913041989a4413760dbb05b9833cc1be60e8b04798292c482d236f869d832ec76060b7306f987ea41ae6178b1905485be1e7209049f37c31745d012e6f870985d946571266f8743880f415f60d971600489be62b20a049e37cfb446a0d2c6f86c48274c685e242f15ae834ec16760f3b045d8c62c4d5a3b2f1d3282dcc3ee60cf30779835cc141609eb054d8216c16160ceb041d8206c16620f3105f18f9ec769e1789065488f3412aa0f331e5a4a2be17120dd3064383b9c65020e9d04ce82f72765f09d3069d83cec16e60cf3055d820ec5e15252f8600824f4189a33870426484be2f1a087504be83a0c629d262f870a8e172745f282117708bf0476222c4e9e17c2c74505e342f8769890be1c260d1310154a0be1a760f3b1ee782dcc19e61fb105d8835cc161623cd1d8882cc27b9f0d3b11648d73e16e60d731d884e73e17120dd31e6783a74133a2acf158785f741baa2f8e9567c7f5413aa2f8f05ee4f33e499e09d51e478ca02499f093d19c78f63c2ef60ec304e18b6925e9f267b060e8953c17c53b4f86c4838f4149239c706488efac19fa17b492a7cb76c15a62745069d4c53e1eba3eba90a7c396c15762c8a9727c5dec671d364f9fdb8c6dc7f362e1a9527c2cb46f1d324f877383a5c580230dc9627c36241662348105a8829246d6e38811f058e0625f1f269707734de3e568e278f99c78ee3e2ef62b8f84d3881da671f0e97114748e3e7b8e0c409ec7ca0dc568e2c01064b83a5c1cf6177b075385f9c4ead2e8f8bc683a9c134e0e7b0bbd8325c451f2c011a234f23e1e0e253706434d23e568e3a0e9247c242c5dc2288f85b98396c7c15208f86258b03c5f812f0f86e9834bc1b5e0b6f1c1d4ac3e17120dd3074e826741b5e097f05bf87f74165a310f867383b9c1cf6177b053d8379c781d3a0f919b8a83e688e31870bbd8f03e134e20d69607cda447c15340f9966895547c162ee09407c20041b120d310548826442f020a4906908841a57ef0d8904188234416a20a4918bb82d9418e217c894fbcfe6c17c531f786c48bf0468ea3a6506988264414920c15136382aac1d560b730fb98c09a49ef0e3d048582c2c11162ee105b9833cc1be60c1b068d82aec13b60a3b05268ac5c432a09e307018288c15853177840085e044c9a1fe0973bc29ec16f60e7b0bbd8339c190e3680913bcea0418793c7784338319c1cf60d7b067382a5c61b930779faa8274a40ef17e7106b4fede13760dbb0679837cc11e60a4b18db4cede1e62)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe851d329be44762209ceb4d8c20041b1256b1065882ac410920f0f06c783a149d630a773b58c39a4f02156b1871e8274cc9620bc30be187f4c13fe0ce30bed82dcc1ae61f8b07428e994159e09a51d8894a42c9630a85285882d7c149e0e6904d29ce44ee2150b1b218938c4826275313b9887e3c652e0b4ebb98cda9c67ce659121a88e994a6a2765105b987fac44560e5b055d833cc10760be3306882f3aea630e692c9887dbc652e45e105df564c6134a30ad2aa094a4416e63b4505f1504c61e7e0d4f073482694785d4e318600824f4e4620b35079a822d4d5a20cdf049690742e4637c311c2a97744f1a20b4ebe18c39a45e1e51d122f082efc134a4090b218c39849ba263d11d8885f84125a0d730bb9823cc13e6336b14108b86cb5a22f0f05b987dcc19e60df3069d82f6c13760f5b1c5398982c7a36dd105a78e154bba30b2d106b5b746a4a23ec0a6e8c3004127a0b35079a83cfcd5a20cdf1f6091344643571d1869693102a3a3092d119b587463fa25790a0e8d03446d4e33e732c88254486a20dcd1d328328c44567650ad68d6a441c796ad185968ba3a95a3080106b98282c3f1671a10bc05f3463f160a4b05b9837cc2fb60dbb1785593461a460e78a268cc36c65b578d1b2c8963466d4e33e721a88e9946c9e0f30b068d2d441c7940d1872a88654157609bb05b9833cc11e65350b3a8c242c11160b7306f9828ec99214b5197cd884ac10f95351848582faceca143518400838f43f16084b06258292c16e61f730679837cc17d617db06f58356c1b76090d3ec88ced41bc60b03055082bd2eca30d0d282882432cca31f6b057582dcc1de60e5b061d8a89ae4a30b6514565494611e62e1b0679826ec7f355c5185fc85e041a823c3aba28d46446ace3bccb228c38f413a60bc30be183c3c62b5485185398832ae0a31f6515f05414610020f313ab082cc2ff230b0b06258cedadf230d3b079d82dccfa81579185d290e42cf23092f106b8327af7230f3f0fb782efc652e39ceb9c8c7dac6b9e7490b1c8c2cb4499d4391849691c42fb23287f071e5764610020ea1062c5364658b621c8bac8c865447625540b2c8c35cc13e60b7306f982fac2fb60f5b169d5464613a63567234882dcc121617db118b82f8c14960e231d5851a463f160abb36a056a4613e6336b12738c9fae5230ba907a454a4610760a3b0679837cc1b16088b284853246429e0de2ba48c7dac19d60aeb05b9833cc1de60d7306c583c2ca1230e892308826228123554105b982aec432a4a4114fb5dc461b1209d306328b0b28e23484125088362413a608650632833dc163e0a4f0742839a416be0a7304d2825543ed60ceb057582dcc19e60ef306b98362c1e163b111203826248c2272c1051685decfec20c9ea308c20041e620b3107a08f4129423080106c49a04419620ab1078782a3c14ee31470742839a4f0220d8ea208c28b4782d781184d29770419116811b97085e543f2a08553ef08273c1a9e696105a7828b45ab577e1a3f095f862ef60b7b25b051f86194e0ee71f90830f417120dd31d8b88e842f66345cbef0c2694b5c20bff079f827fc8bc2378f05df5178610020d8905168cf9c4bc236a717238c2d41e6217891c408332440fe26db045085e041da238bb0bb956b861cc217e1079f98982e5c30e3d04e999d843fc60813049f8273c1d0a0e6924708ec441ae60b73069d8334c17fd48e1afb09cb04145a177b04df9fd8616f62b8eafb0d550416e60bff06699f5041e756761a1b0820fc159e0e8539b09f80296c332971d4b5cd861cc217e1126782afa86c35e6106a783a14aac20a7305e75d58619822be6aab0dc584179e696105a7828b458dd696198c3964045e6d7161873082f3c615a3ec1126782d3abcc35861073083a142fc23b110479833cc137621951856989849882786104d358986499e0bbea130c300416f60a4704d385f9c534e0c412c808a77c1c7178618bbd9cb02b0c30a8504009ea8414020e6910ef99a8497422195055d836ec16e60df3048583a2c14960989375083a2297437d21171483a2c1b160b7306798282c3f160b0b38d0824a4516e72c1181685dec630e09a73d105c6861b120a4906488e2041262082d07685ba8610020d8907a0826c476b166a18539977045c517aa184009f2841e7e0e693790829cc615a79c10bc05f2861cd26f213a50829cca94174a1be909d482a943080110ca8f0fc157609bb063f82dcc19e634730745823cccf823d0507445bc8610020e5b06ad83d6c61be0b730679837cc12160e8b0625827cc1d126a210bc05f48611f23ca51888934866aae2a0eba90c2004f9827bc10bc0948841d160d8b2ee082dcc19e617ef055d820ec130a4901184b85dec134e17e714fb9e886145a20d705df5a8861b120cf133a082922a443080104c483a241be208a106789e7041b120c7f1a3999f0416e61f8b05158292416720cc9056499d041a161f730595825e418f20a23140459f0612163b613ee05ef061ae630ad05b985fbcaa820985051692404fb83278f05df577061d16178b19b982dcc1be60cbb173983b4af3830e3d28e085e2c66e60df3165f547061b120e3d04c483a2417620cf1052487e2c16e60d3b194482b4c10fa0d03136852b0612ca23f2b960c2e24190e0ee71e1350b0677be7cc1b26082e2c1de60c2b04ec85fa4533d64c18400826241d1240c106b982dcc2f9609d905608c57a81830801148b820ac19e60b0b33a087ec4cb016741840083624199209b11e82824c296830d8904e983254102a6a4105245f50619e60b0b145b5b50613a6231717538c952aa83080106c48242c1d160f310598826241d120cc907a0822841e5231c0af20c3a2c1b160b73067987e2c16162316a320c3b94f4830bd107a456906134209ecb520c90ec10654a418bed828ec16e60df304458a2daf883082d05688bb8416614c418600824f4166a0f350bc68337af0830985057756106189a7d010426521061802093d057483ba413d20de906bb824bc18de0d6f0fc0821041cfa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b69227496fc4169e089d07a7899ec4e7a35bf17a7834ec16760f3b041682dcc3ee60cf306cd8316c1bb60abb0bdd833ac10665aa9049185d941c260cb31dc3892f449e6179d068182c0c14922f7304f65346696d2177b2db45546613a60ad924c48227415be267b139e9ff242ef60c8705a38371c194e0ee7074b83ce4580261e90422948648bd20a1907658e7741395521986c482e241ba643e92454833bc41720e3105189dfa4106a17e5068a8245418660f490519829741192083d0524835741de237babbf4c2e241ba60e65067282b941e920c33049482774107a0d9d183e50fa660ee0de305f182ee41a62095105fc938a419dd45e9bf748378c17c60ca31b0e8c2744c5e0ceeb0f4c207c10e23a7abf74d22a419de20b90718828c47dba1ff9060285f94192a0e63041a831e415ca0b2b32d487dcc1b260b3b0569533a6615a74e99d88949c2a9d30df1335085e0289d30801071e87ffc16d217690597826bc175e086f045785e3c134a23b306ea95da658020e9723b4c5decf6d30b7b2db4cca5cefe16b698606965a296d30dd3053d82dec1cf6177b079383a5c5802279ca6b4c28b4cc117569851695c24a4a23a653cb4cfb049b915969b8b488734cd5276a8b8b4c20041c7a09d327d4820cc15760ebb04dd82dcc3ee60cf3048585f6c17b608f3343485da43ed208e907ab825dc137a0a2d05f18378c6c3a309d06d183344b652178eb434c362480d21f890516906a417c5406985169f6a4cc123ec112cd53ea6124617650400838f4975217690474828b460854ba9840083624fb520cb1055893ac2fb530a2d33048c1dc17c65709190d93642cb530dd3077383a5c14ae3815061982b8c15ba0d151845506a613a6092304198966c77b63ec0bb54c20044e160e3cb354c274c17d62be50ff556aa613a60833049185d94770e2e6f075185e746bf2353ab654c396c16e60bbaba54c364c16a554a986e983a5c18660ae5111d562a61a820a18b454c2244126148a9870a839648f9150a986ae8e8fac15309d304d19fca641e209e2af94d982411860876a794c367461717729871e821f415862497072d5eca679c2090aad94c3a1476c16b2986d182b8a96530b57073b914a42ef60b7b052385f9c652e5901119b93fc417aa6960a294c321c1d2e328116009a5829253324f0bbd8269c2fce590104268313413ea6a48a714c26141cb229ff07638271c1cf60d7b042382f9cb2020938a914cc4fc1271622986169f024ee917c29a10496fc2b853177b14579cb02985329d73a14c7f5448ae28aeb214c20041cd224071c1382622d0530bf11656520a616e61f73074585dcc480d40298bbd9ff2616f677f0afe4c396c5a06095aa7e4db724c7920bfeabe4c36742f9167c9877883aa28f930dd305a38371c194e0e97079c98824106963c985398269411866f911d5d5b726b99251c8a6e4d290453ee30770598917267f6e0f30bce4cc75c180159c9868282544194628cb1db054726fd923d5520e4c34748bc17ec9872d8356c1eb60b730679837cc12160c4b04f98cedab5930b8906e98a2bcf99247e0a964c23bc13de28af19c75f3261d3a0a3cae64c2654172a085510ca89d3413760dbb0679837cc11e60a4b3864cec44676d50c9869582cac16e61f7306b98342c762228b6bba4c348c17226d492da48330ce8a15b49af2482dcc1cb60abb1f058c9549492374d374499422da93080106ca83a94bc920b7306b9828ac1cb60abb1f059b5047f762ebb04909714416715e4984859ce2494914e498600824f4166a0f3504ef830fcd5a20cdeb524c21d412f94a498400834c41e62092118bb835041682404905b9834ac1c3617db326888a5c13c60b390666824ac1c9a0df3050d5012614560c1b059c9934416560cab0fb9837cc3fb6091b04f188a5c199a0e4cb9c4c200412160d2b0bed8cb341a6209e305a882fe462ee0d413268516267c160e5b06ad8823ce3114989919b9df82e3130b73067987dac831309bb37448bd32bd130ef305655ba261b1209d3064a830541492083304c88248cf9120d3104fc85fe412f2244504f15f2261a16088b0fb9837cc16560a3b1c43837e413c5788985b9837cc121609f324845c22613a6096504aa87f9410663cf304918244c77e20944ab84c7e2c18960a4b05b9833cc1be617db06ad836ec7c1629f6a184c38f416fa1f7d06bc5b4261c7a1f7d0bbe82d12aa1325db042359426cca20954a284c27fc69760a7304618dcea92133ec127045c4261186091d2df8584267d823a6519db5f8261ae66a08af04c3d74125a2120a704c3cc47b6e0b30ab04c39846e6d6609875b82edc62cd7a09844889622b4130b1d05a75a82618963a653fc85c82668ea2a26a904c5d944d216209a2c08ee7284130d2d2e045f026f9a209d2ae04c2e24d012177b064383b9c1d2e2c01061e890dc580d680985bd8269c2fce590112978b01a80133b1137c85ffc61c7a2c65185f820129fe32027069c5dfc6148e17e71a3e96404404d7bf186ae83aa2b7e361d104398235415aa0dd50bea8b0041ce609731e1c8325c152e0e97073d835ec2ef6084707538345c124e0c6705bd85f9cb76217cd0742828b4aee24c412d78835dc691e080ead78dee44a5e20c6f1a4782afaa5e338552e7882694466e0b4eae78d13c4f1e2679118568ec44691e0b4ea278cd23c137d78f1b3c897704127a348f05a78fb7c1cd20e892800823c41cb20e251c21820e2aee30c01049e83984b8e265710574837a41aee092f0637835bc3ede21ff0fc7839a4a1022cef0617595c610020d8920b8832c415620849078782a3c9d620d8ea0b8dee449ce27671194b826fa9ce33297055f5d9c6652e0c9f3d38919c6134a0b4ebd38cc2b4169e0e692938529c610ba235f1152549c6100226df0bc09bc84f3815c718600824f4166a0f35065a82fdc163e083f049f829f41e7e0cdf05c68353c3fb209a507349770459de0989060f83ac455be0e93056256ec61c7a09d334d887f8c102617d3054782ffc16a60d3b05b9835cc3f16) (ReplayFast.packedGroup 6 0xaf7078f82a148b4965a5871792a928b4b59a5072792a92b34b0b892d5292a9416921fa5042f8257c1ebe0a7329128f82c1ab60cf3062591a967da27724bd52c238cb9915aa584d283d7c954b52a505ea8e73aa54b42a515878933a854b17d51ce75f2961b8609b70447821bc3f3e1fdf077f82a141d9e7f2538525a2963ed66a0106755c2961bfe50a584d2982961cd27d24a052c28744c0d7f25873493c94134a0dfea792c37fcee4b0b1d1f058396c1eb60b7306f983a2c13e63b1104c487ec4de41432599fd83d6afa4b0a732f425749617120dd3289283a74133a090f06d78277c621e69258bee87f5417b97125ab628339aa24b0e3d331287ef41a3e17df051f8253c1d0a562584d2997e2cc4b522505b482ddc1c5e0b2f2512d30a4fd0a24cea912d20943f4a0dd7077b82c7c149e68250fea8a2bc2ef60b7b04d385f9ccf216825858e96fc2904b73c5061b82fdc3fee089f041f824fc8f8a4e49262087f54622a28aea3e2c39841a9e09a50742839a4dd0973c5aee282494134a1f8f072792ca2bb8b69c505db8263c1ade095f20c29d0a4b7e20b1d04e75a716b58a0bd7057b8217c838961c5bf6282002838b0a8523625fb161c3a5dc118568901c762254e8ab62c39ec14f63296a362c393c1cd25e84ad62c2a14e98a08d706bb85ddc18de6cc52df882c74f5096cc58bd497a143f1d74c5b5a29e31411620c8f30025e316830a0801064083adcfd0a338f1ec785dec134e0e6706b387d9c2fce32d704569da1473765b45aafc92f62d68b5345072b9d0a49cb15345b2a28323cea8a1fd5145785dec16f64e70baa2d6fc4163a0aceb2a2de51411626004bca2d7e143f6a72450fea835a4650228af078383a1c2ef60e7b057d82dec1a0e09a707338359c2fce0ce706cb99a12e48b0c011927899bcb7e22b470bbd8341c134e0e6706b387d9c2fce0b1710eb92a14454a0f5d310285e8418820bc1388257e1618020b89049e9d0a4649e266f2df88ad1c2ef62c0704d38399c3ece17e707ae83bd4115a690505f685e8418821fc105e082e341d06097d04fe88f5c1cba0c0907a450616f8527e8585ea8f33abd0b0b1d26745ba16163a30ad29385da16127a0ef5109759a1618024cf906e95ea161a9e1f8f14eb9f0a2950b0c0105c4824f41ba617c10620837d42f420ba1348287ed410ba21d72382832b457ae0dfd04be82a0cae0a0edd07a487f241ae223d705598264aae0b21211e3b82f328e0b0b89049e8374c1eba31a52f0489aa474a23c771dff827f41e9a0bcd0fe4836cc16e2677906198355462fd6905960383d74a8097105849e8374c4116085d25388d06477fe0ded051e88f5c1bfa0ce70559825f41cf60c3305418345444e56205849e95014454a21d71a0c83bd41bfa26a8aa02cb01c115a31dea202c2074615a50053a748373c16ae7ff8a802c9cf474c96005abec82c741ced7ff9840e8c2b4aff20e573a74839daaff373f9046b82f5c186e0d572afc9b7e4d2b173f9ba748393c1a9e1f8f2afc96a64dbf309d526fccca048ed20c86aafcc2f54fc7165f98400838f43ffe0c35051a838d41a6a0837051b837dc2fee0f2f078f83b7c1bbe1fdf071f83404110208bd075e9fde413aa0bd519408253c190e177b3db4983e299f31fb5042e8ab5c17ba0f5d056e88a9442d20c330be082a4c16e160f9846f83c74cd317f79a7bc8237c123a6698a7bcdb5e4103a737904a759de617121fdd0673839ec1e0e178739485cde61c3a0adf31bcc34b468e632972e04575e6105a3d96b6bcc274c97b217d505aa833541daa094f0734914e4113a0adf30f4899ec4e7a084507629d4e4130a0cef10ac991e466160de304918c1dc10660abb05b983b2c143274790698821e413222b58ba3cc234417f2361cb23cc5f34105a0a31071893ee41a760b3b05b987dcc13960b2b050c8f8044d214fb984e982b4c1da60d9306098384c10660abb075d82dcc3ee60ecb069587dac19960bcb075582e6c14b60a19062c926e42ef60b7b315c526e61b120c87077391ae4192a0b651080829241b720ef132d4942a41d5146b985c48255456b20c15046489c544abe0f48b15cc3004127a0a27069385f9c182e0e172c8093ce449e60d7906768208c11e20e2506ec82d641eb20c4104be831d43ff94f39860083624127a0c9505b28381414920ca31a8483ac4158a0b19078c8a01c1882097d269cc37d41085753984e982f84794a5938a29cd04e42f9a4d20ac9cdd5641da60e13041982aec557e0ebaa09cd5824c7217e3984008362498720a81068883c44cc120a2d071b93964113a0d371adf834ec16760b730fb982cac6d7e2690a61cc20041c7a48390734933a42ed21f6904748c8f29073178f354c96fc48d3235bf069d82dcc157609852d548213aafb30e5705bb85fdc615a0e7707349d3a297b376990734977641cae0b770bfb933a2bbb30801071e9a564186a0a35069a87ef4106e0f2f068082204117a0ebd334c83b148db20ba53db485dec1d2e2c0105969df828db309d3044e8f5b4c3d2273d06d29dd6410660abb075d826ec16e61f73067983a2c1a760bcb04b585eac15a63cf3206c8f29414b23f22a06cc398417c20c590596832e4aa31775984e98384c1da60d3b059d82dcc3ee60ddb054d8fdcc3f5a2a191ece82ccc6df2082d35945d5661a7608bb05b983bcc1b960c2b1a5f5a56682b2515926b4838daa2b34ce935b4822ba82b30c0d2d2c9396489d25bf0a72cc235c186e66090be68c93c568e3b8ead2cc20041b12089d2acc82a041a220b1107888235c186e0d371adf834ec16760f3b05b987dcc19e60dab055d82cac18d60b0b049883984db3209d30419828cc1c26539915399ce64d7330dd3181d9eda2e7330e651c4354e6610e20d653b588251417e23cf2b6ccc375458024029074b5566610020e3d267482da42ed20ce9059788ecc4b7a08d506ea839cc5802082f268c83a5aed330d5704a796a62cd3321cd187d51a66169e089d07a756a661cee4a98b54cc28b490a14a9986c4838f413a6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa8706bd823ec138e0f4735268203c137e0abf04578237c169e09a53b928f0bad49b08c32226825dc1cde178f04d283c742fc23383072c832e41e7259c914ff511361c7a504d0bde82a3c139e09a53a7a54136f61a5f8d322883c74159d5f8d848e92c3414ee6c64bbc6c5dbcec19578d8400838f4c21a638d0bb4839bc115e08c3108e8a85ac71b448d0407826fc11be7a8d040e9c634169e0e6904968e8bc1dde0e59070a9b432e31b3e0b072d8356c1eb60b730679837cc12160c4b04f982d3c74ca70c8bd46d92347c160e5b06ad83d6c16e60cf306f98312c13e63a6505a78269476225540b246d19c497b1448d871e8274c1186470d0bde87f8c10260a8f2046cf2ec16a60d3b079d8cbb416e60cf307709f8228e1b5b0d3d86d7834129d5b0dbe8683c74961b70013986c20041b120cb1055891042fa1b0a7727068b56ada1b0b89101e8f57c19ce09e7073d82bec154e0835047283394f482393eb086c38f4177a4509055f578361e3a2596b706d7ca41c6d4e0d840e9c422ec1b0d8f059f821dc17fe09ff05df92034881a3a650fc58312c14960b730679837cc2fb60d5b06dd8f55453ed440dae328ecdc1cb6788907ad520361cd2600cb806c5ea4179e600d8bf093f22801b0a7304ca82e5410aa0e5506c782cfc10ee0bff04ff85dbc177e274d10ca826ec19e608f33efac879c7d8245c8b6fac3034f6d2177b064382e1c168e0dc7065383b9c1d2e1f97194093bd43f5e0e6f0bb7829cc9ce94ef5871e8274c92ea59752dba939d42f7a1fe3040982edc151e09cf04d2839a4f7ca081d14178234ae9eb3abb069d8f5c4801144f585c48374c11ca0e19041a9ae641c2a0915045c83d242ef20b790fe49625415660ac52c808e76c104d5b75871e836f41d6e0f0f1bda85f6c16e60d730fc58e994159e09a51d8894a44103a0b2d2d64565d617fe09ff273a525d614e60e5506c782cfc10ee0bff04ff9b9d6b9920bcea73ac2e241ba645d507328355411ca0ce5057283ce41e920c33049482774b26a08f9071e8274c3fa25b3526da8363c167e087705e7839a4a1927fe53904824b4b592083d040e822741b3a6fe504198248c13c60c033b9487df486123ecd04c882a441bf231c104b09e8529b6b080106c4926d4ed6a0e81068882c44491e2c66a4dac20041b120d81065882ac414ee09a5073482c74da2976b586c4952d4129e739510478923c681e0a4904c882cb41a62083d06ce8afdc702a0e4b14479c822a96b0801071e8274c134a0e693d9a828d41a6a0b2d2d64820f4103a0d9d37f2820cc12460e1306598dd5c3f597b35bb928e8bab66b0801071e85da411d20f5704bb85dbc6c3a0a790695822ac16e60ef31348821ec1a5a3b64ac9ac20041c7a66350bb4823a41eae09770be7839641a0a0ca31b0e8f87413c56635a01a82f3c14ee094f06ab83624e86a084f14ff95c2460ee095105248e9944b8d743586c48f82c109e0e5b14ff95c2416e6095105248e994121625c6a01ac39a4dfaa48a90bf75bf5610020d8904d297f249baa3e0b33049d75419620ab10fbb9e04453fe3077040e9082412a23ce6a6ead22a419dd75d59f0591014125a5ac8a2eac2e24106a6b990bf283854122a0a3307a48232412ba52d50bf783b5c3eee17cf06778213c134a0e69059694b24ee4a7ff8a96ac20041c7a1fd124aa8310cb20266090ff382bec19f648d50fb4823a412ee215ca46ac3624b6aa0e6933aa8363c167e2fc117708a08414923b111a4059d56134a65f9358a9ec52b6ab0801060083624179e0a7704a78823c491e3a6505248d20411a20d310448839041c52317734aac25c454d94955a62a96e54106e0df7059f8253c1cd209a5059696b24103a089d056f8a27494aa32330485529561b120a49046889a441a620b73044883a2c7e7d4c558400836241eae0977048083c042ede2691144e82dcc14920c0b04858234469022b410ff083aac134a26330fb983aec6e995b95ae4a90e541aae739585e78823c14ee3a64a1cad2a54179e208f1247829dc10020c0106c4824f414922c4f0468839841a6208910720838a462ee097107108310414f60cfb073d82bec63ca08470ff3948a2952b080106c483444162208771247834c2b92b080106c4839a49a2a0d110588821dc491e3edaac4ac2e241ba60e1905bc85de43f920ab305628209c184e0e7b06bd829ec188e329710f95ec56134a45891d175ac5610020d89065882ac41b1e09a5368a820744b756d15a08a9dac29a2b080106c482cb4688e081d044e9b85419620ab106c79dac4134a41159f058ea2419115e15bb9298292dc2b09d328649ff94e4127a151f588ec42f42b24d51a078955412160d0b0585831fc16e61f730679835cc3fe61f8b046582aec2f760d8b23b283654b7c94815849e838642ef20f23189f830e2ffcb17db1ae792902dfcb0d8906dd89c541be6099113e151f9695ca09d2bdf2c34b4b5915be586c48274cbbca0a4904c890c246e827f28bef2c39441e995de58400838f413a609290468820cc124609e31ba0834b43efa177d2184829e419660a91077c836742f020e21067883aa41b420d5d06ba8abd2d5cb1fff067f52b964ffe6b98b972c7dac19d60b730679835cc1b164764b672c362413a60c1537b291d941d16098b05b987dcc3f160abb04a58292410667f6585d882644e0a16f65904f9799419c2576584b082ec4638147659d88990a2f6cb6e8904aa56d9617120dd3072c938a48b020bd11205830cafacb09d306b9823cc16e60cf30bed8cefacacb3b11321489bd41d16098b05d88264416e61f7304a59c1444d215e6584e9835cc11e6209f05b9833cc19c2096107188392c137631c13828820cac4cb0bf10ff28aa4419115c65a9289e5a2d8cb52511f6096342e8cb1fff0667991961cd25064a232c274c12aa0833049182b8c5c9a3740a832c5f8483916065b3d28f82c1ab60cf306258e9943ffe7725066759e963ffe60a506675ee967da20e1d0fc582dcc1a760ed3056982e4c40e57da5b2d292a9417ae) (ReplayFast.packedGroup 6 0x427db9de9c1f4ab795c7db1c88275465020c870bbd991f616f617e72c8094002b0fb0a733df65a1f661be0bb11b3a5c1f6652e0a7b05bd839ec2ef60ce7074b834b4977a47bd16009cb028f7b0b8906e983a74133a6924a5dec7f54515d73bd85c482d2410be0e850734834b41ebe4dbd85399dc94a44955bd874282cb4b34945bda8de82074163a69bd8bff83cfc1bfe5c1ca8deda8f42f5209d505ea8ca04190e0a870bbd823ec16f617e7219e87f94de7a3e0b3b1e99e741cb6095b06ad82d6c1eb60b730fb9833cc1de60df3074587dac1936096b062587eac113609f304aa82e1491396f3d8bff83cfc1bfe0bbf2e0e82274652e0c7f1a3e9cb946ff6095504b28247a867b453d1f0585ffc1e7e0dff05df85fbc652e5000a29ec396c12b60d5b07ad82dcc3ee60cf306f98242c1d160e0b0625827ccac79763db3ce91672ac7b24071d88827c415e271a137905a8f610020d89202e947747c160e5b06ad82d6c1eb60b73067983bcc1be60e8b072587dac19360d3b0625826ec113609f31f689377413e20bf1057885e041e5a0a4904d88c37c168253dd120482552a7bb09d3064a8271464e6083304998234a9bbb080106c483a24191209410bc082c84e3ba081519f05c776cf3a218ca8eedfa7417e20e6920ae91374f4da72e504aa9eb741cd6482904b55eb76f23a72dd074588ec4c9b972dd87448322419c23b1104b082bcc4a9a0ef3156d87eac478d64dd9cba8274a89bb0815286e83a2c16e60e6b055d97d72a1bb080107448322412825764afaec38f43ffe0e8b04c58362c16e61f730679835cc3f160dab06cd8316c1cb617bb058582e147cea3b1125b692b44ceda0b5d28ae8280cee520b7d0bbe92d02a2bb08012d208bb6a82bb080106c48274c10e20c8907458262c1b160b730fb9833cc3f160abb04a5831ac13d60a9b0bdd833acc0ba0c95040a9147410660a492b8085e74112670510736833042f69605da48e8274a80bb1fe5073498e74cf3a7e9d043882594c4c9679d84e98f82c1cb60d5b05b9833cc3ed609bb248e58e76cd3a419d05f89cc7476220d7305b983a2c499a4764a2cecf82c12b60b5b0fb983bcc12d61fab30cec2e14d639419dbb929fa762ffe0f3f06ff82efc18fe089d200e59a7615760ebb04dd82dcc3ee60cf30745825ac11e617ab06ad82e147c1617ff079f837fc177e401d044e99c7417e20c7ea44ec3cb410020d893e9699c741a420e09057885e0414920b41120459c7610020c89156d87ec44f196b1d85f885e4c4641731d944683a241d16098b06c582dcc3ee60cf3054d833ace23a0954a28ec21c4da11791d871e8240c3f261fc4a48eca4041065711d871e8274c7f1a2ecd048187ec410fa0bb50bbe8b27c1065661d849282294164a091f2bb49b7d2943b21953236826ec19e608f31d885f076d2da0bbeae0ed007417aa3281064383a142ef60b7b0bf39c074177e0a2d38065c076652e5901069699fb2803b2a4f22365ffb66aae72c10bbd8269c2fce59012c2059fb6180263ed049e5efb610e60e5506ff85ffc1e7e5ded373a58fb6148e09a70bf391c02bbdb17cd3cf682f54515e177b051682decf72179edb960828b478fe177b15c782efaa3db0a2d3efa587b63ffe0ad706d785ebc14de0b6f2376887fcd1da1f6ea376d6bb4125a6cecad76c87fc3ede0a732456832bc113a1f8f07579ee94bd096ced8fb7829cc915a0caf074292094d1da09a50fc75a3b67c160d5b06798312c74ca77250fc75fdb61ae608f305b9833cc3ed60c4b20c459db6f6da0e88a3b6c39dc652d7b6d8416929b4e2d96b6d9e798ebb296db0c2d35365cdb665022457064358db617120dd3041a8339411ca0ae507a483ce418660bd111855e5b63ffe7465065f5a5b6915a5f2ca4b6c28b49019716d874582dccc4d9616da2029749282db0a2d24068273abcdb0b151e455b9b6b8ca3d1d1d325d9b610020d89065882ac47d8d7a6da0528f9d2b4db0c9505025a9b6143a746ca536c268c15a224f70598589b61b160cf3058582cc419a20f5125685d1b6413e5e4123b2591b610aa3e1ea236dc2b4177d786d8400829cc80da0b810597922b4432e08aea036c38f4af5a17bd049f922b4432e09beabd6c38f4975a0dbd041f922b4432e0abea5d6d06b4f95a71ad2cd6936b411be0e8505168dcda9b5b48ad3cd682d3c1d0a7d4ca2d6c2694ee4979adad0496fc2b35b08010740922b41c6d71ad840083604915a080ea0d6c30341802093d10cb82cd41e6a0b2d289291f841886177b04d382e32955b3a2f12478823c589e43251f055f2b6186a0cdf245683cfa995b0e85325685f34fb4964adb3048fb6cf6523e0aac56c22bcd15b176f2456c3034805970ad86c7821dc13fe7f2ca056c8a541a717f2d874297cb6145a480d05e753cb6eb225541115a91782ce5b0a2d33048f5541cb60b73048596ca41aad532d853b89b6c656a730cbe96c2c94e99a30deb696c2e241c920ce50504914b2ca5b0e690bc7514b63f0a2816bc96d20b4985a269105b9834ac18f20a7904c88358c56b15e2dae1683622dc5b0d8925168ff642eca2691144e82dcc1492090b1a40528b61b12482d261689a4416e6090b2e16c3cc469023f0ca616c31cc7d9a0d2b059582dcc3ee60abb04759ed92905b1f8b144e82dcc1a563ecca016c7ffc14e608c32f6682da41eae0cd704bb82ddc145e0e2f04d782ebc3f5e086f0737825bca39a17a907aa82f5465020887054383a14145a0d7b047d8271c1e8e6a4ca8e6c5e3c134a0f1d074296d12bd9b0e3d04e992b343fc608130be982edc151e0e85051690232959b62cd0742828b4c21962cda7a6826941e3a4ccd073492332999b0c5532665d3361d121fb1162659336150a44cda4668203c1c6e0c9f2f4252336819a730d05169b83490a140cd86eb833dcee220a2d39c853d36169e0a8506ab829dc149e7568bda6ca27414915b4d87098ed94cb5217bb06c987dcc16760b52bea6cf82c5d2209a5235253536dbea400d37069de34af1a17a907aa8ca04110e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcd50bec82f6480a658533e4982824125209a919108bbfab0a70b8904e98374cf3920c293029cd0841079405386c4824f41ba60abb04dd836ec16e60cf306f983a2c2fb60d5b052582b8c1946374106be825f410860a53061993c4ced260ac4b2c9c3624f5260abb04dd836ec16e60cf306f983a2c1a5617db06ad8292cd7c6769387589e724428e08c9124a5ea4e171209d321719a78c1e920829257258a4e1b0a08e5240a5f24e1ba60cb9350982d5419aa17d905ec83894158a75132789830cc15ba0db32f09820f4f2460d9d04949e38a9e2709d306e9828cc14ba0ab307a69508c11224b138464820cca6270d89055d836ec16e60df304858292c59997513871e8374c1046092305119784c18660e53052e8200ca846087d04648a032bc2709d306e982b741b660833041e9e48c1b3a092937f25a84e1c7a093d06e99a78c15760ebb04dd82dcc3ee60cf3069585f6c1d560d5b35f18208c1cc60a23043e8200c12fa7801061c87ff41d320c930702830ccd7320951068a8339488456be385c4824f415c60ca31ba0835f412fa0f590421830e414a60be925b4835e4122a089111df5a78e17120e3d049e90b8c1e9217d10464833947b7e0e5d19109ae641122280d18f2825f410060f59043e830e414463d3aa171c274c12520915076e92da4107a0d9d04198248cf1c72eff071e824f419460ea30fd98273414a60d4d04be9e0043ffa0d7d0609821f4d9520cb2bdb1d458c181a45632eb1822c4145a0e77073485f849e595d6384008362483867563bcb69728cc8ca0dcea2b1c20043ffe0c81072b832dc2f6e58a2a8b1c21dc1b1e61ed3d5185ffcf94a0b8f079f82f3c1cd21fff0bbf833fc1ebe092d3c018227418fe72e534d182e9417127b690bbd8321c168e0dc7065383a5c650244c33ad185fbc1c2a0e59041a91e8c15ba1fa32e1183c1414527a40a3d1c2e241ba63f93061983ce41bca5e6d07a458e8e3f160c4b05b9833cc1d1608f323b25d68ecaca08f31410833cced4609bb2b515a68e1b122f6132b29494411e676a3067982554189628bf18445da8e182a6f64ab51c25541cca47e4a351ddff4c2057aa38fff832fc19be0ebf045f8303c1b7e78a2a151c3a5c8a060996ae51d628c19be0ebf045f832bc1c6e0e853c51d9c8cb80558a3a45683a14145a660930f69eb0cbe46496d076757c8eae4677232791d25b4119d7723b39197072ae47496d072759c8e103a6b233d91c327c915a0b5eb591c2a14eb86080f055f838dc87860e69250e98f0c177d4d239c7a838f2ea470b8904438361c6502395ebc91c281c18ce17d105e65248e2fb61fdb051d82dcc3ee60df305558366c1c762c8d066d85eec111608530789824c4196609ad05d683bb4a7860efcbe11c3c641c715c23864383b9c6502083cba11c2fe415c55423840387e9cfbc9442386438ca047dc9582386c48274c428e0bb1052482344126208333eb28248c1d463741042983c4c196609ad05d683bb41dfa0cf529e1c2ae4451163c384d29133287877c1d053993d32bb870e6905f082a94858175c3a4569e70c1d6e0a2d32285e70e10020d8928e19f0741622672ca8e1c20041b1241c3865882ac4a6595ec3a76183a8cfac94ec3871e8274c8d86087cb361cf25c1a9546c38789820caf587496d06a756b0e122209570beb836dc3f6e42c2b161c5e2c8ec942c38742831dca14a0b56b661d22b418ed4cc3b4619e30cb0f954c385df85ffccc3944c38bff8b002f187097f05bf9840ad1871fff05cf8317c1abe6382b061d6d0c2fc617b70747825bc1cbe0e3f057f83a142ffe584306e756d0e3ffe0e2d3ea187e942fae0ef730a18367afa871fff3ca187edc131e095f30a1823faca870e8b158083bb2f2871fff3f21836dc191e085f0fbf9850e666e5c2929c15f90e3ffe7c43053982954b4860bd70feb827dcc7060b9ead21dab94171e176f043b82cfc18ee0d8f34de5f10ee3060a8524218244412ae0cd7051b831dc16ae584384d29a10e1cd25e14a421c7ffcbb065783068782ebc1bbe1fff067f98194134a0cceabc1d6e0c11620b770bfb9820ab70763833b7e926241baa7feca9c1c2decb9056383857b838bc1e3e6102aec1c20041b121fff054083a041a220b11072b832dc10ee4cad06ab5c60e110a0bd50bea87ffccd064a8304588255c15ee7fed068759a0e3ffe0911072b82f5cc7220cb6a541c7ffc99060cd705bb838bcffda0baeae41c269c2fce6a02a641c7ffcb1060a370bfb83c7cc7220ddeac41c2e243ffe670304a482c3cc1070b8f33128f82c1ab60cf306258e9948b5a0e76b381c2e24127a1fff218194c0c1a924929055b54c0e3ffe6103066750c0e1cd26d0304d29800ada071fff063b9d40ec2060cfeaa81c321c150e45038bbd823ec2fce347d2c808dfeae2070eab07025440e815a0de6b081d700c117e7c03069691ef419ce0ee7073d85dec14f60de704d39a80eb20267ed062683b5484c20a7511635f00e165a5efcae01d900c153e0f5f072782694f0056403ac3e824b4d0057803b8fe923f2b0070c4322de5a00efffa5c1d04d2839a4c00777252f425000ee3fa64fcbffed3ff413aa56fd05a753ff6549e0b4ebbfec7ffc113e09df05ef8337cb0fa79fd06a752ff613a67a0134528fa5458fe17cb0fe582dcc3ee60833072d82cac2eca4464bcfec39a4165a0f3f22d694492e3fb72fd07349bbf4165a59a52f7edc4948f796efda37e93bf6165a4a24bb7ec2754adfb0bd52bf092ef28dfb085f07af82694955a17cd26de5cbf612be0d7f3e7e82f54549d7cfdb67e8ca04549d6cfd864385dec16f617e7380e593f691fa09a50bbf827fcd1fb0f5f34de523f61802093d2f3e82cd41e6a089f04ef820fc127e784138be839841d0a587d3abe82e941e7e786d16008325c125a5125073d8310c1d4e0b8cbabecca041e0e0e7b075383cfc125a5125062182e32e2fb4e49194083c1c1cf60ea738e8579f684fa095f06bf82fbc130a5c7d233ecca5c16f6177b064383a5c65022c01313ec34b46aad) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fff200d9429419fd401b849e8274ce3fa081d044e983ac1ebe177f28b1831fc124a0d950592822941a120b09048f99bac15c60ea31ba0820cc10a60c59067a93b0c1afa260104f6832cc17d20d5d06ce9a1acb846177b052385f9cb20236b4b375c38f41cc60e05074c8316419060883051197b0c100609ed0bda835741cda0d9d2c7585dec1d2e44c32e11563ae127a0a470bf396404f846097cb075c2694615940ebafd59f29410021fff39b582e0416d20cd705bb838bc165e09af31d582ebae6d70801071e981acd2d6796b051a838d411be21cd0706888ac14c666a8bcb5d87b44bc27aa2b4b5c3034c2d60e3f2c6585ffac2d759ab30f69632c171e6ae50bbf83d7c1e7e5c1d0556832e4ee020d23040e822741c5a0f632ee19458c18fe092506ca82c94114a574b048f9c1acf5e6686b8bea90a8c8985706b85ea9540c6501606b851b96b0a80d708010fff95eaabf5708010fff832e4f35657ab85c082da419ae0b77071782cbc135e0baf043798eae12de68ad0457824b42ede0a7304d28f294103a4c2930615e6ae935659ab859f9a6ae14e65624a4d5df104b586770112f0987b42f9a0c2d2d55829ccf94a0b8f0bff991b4103a472aad55dbcacb1960b8f3e5285ffcf546177f0fff833fc155a0f5f079f97074103a089d3db1831fc1b2a0b2504529302c123e0ca33985835f49e556f2b855292ff29e575b2b040e82e3c2ffe472b8fff9dff4ea055b2b8fff9ea8cf6c6092506ca82c94114a0b8f067f85ffc18020b89049e8374c2efe0f5f079f9a6f4113a0c7f260595d2c1946502b0710837c416a264cb0586831d4151a4d330620825f412f60b7b07ac835ec2ef60a17064383a5c108644c30529830cc14660a5d2e11835741dba3e4d1bdd540ae1b1249cb048483bc4a7960c3105fc825e41a5608ab05b983bcc3f16269105a59c144149153cbbae582a44176a0c190498996cc69620d0abae5c20042f0231c106b982644b3970b730485824c293970801276585e043f620bb5060c8851c596265b2a765c35cc2ee608f304f982dcc3ee60cf306f98242c1d1608db05dd83aac1bd60b9b049d8312c13760f5b2c115932e1c420df105a89a32ab19709a53e925a32e3ffe7b4b28529ed8c124a0d9505929302c19466b4b067f95d2ee3fa0f5f33698247af697177f04d28bb7ad6970d8904e987ffcc18650a507af9a92cb2020f0d067f8247c17ce17e726c5835ec2ef60b7305038319c1d2e1f8b055d8c884106617d10494829241762099110a39c1445e1a098ab525c3004127a1fff3bc58287c9f160d7504fa825f4f0020de70ff3839ec15f60efb0423833ec1c720c41074c836843fe60b73048583a2c80e54f8ba3c583002ef170c01048f9ae2c8f171f8d3b85889941d4d6b8b849e835d413ea5509048f9362cf0020b73127d838e29b1709d30fff8242c1d161f9b046d82eec126221470448826441d624c8b041987e746f760ebb37f2835743ee6092904059d48c1af60c473c91835d41e1a09f506d09e0041d320e38a645c24f414660f13065983674175a0efd05f497c2c1cf60de72c80825f413ea770aaf85c218c174e091710365dc2e127a1f8d26998369c12fa0afb07ac8251c1c71730b8400836246e820e5b04ad8356c1eb60b730fb9833cc1be6090b074583b2c1a56080b06658312c13e67c0105fc83be41262089104c882a4414921781049485fc41d520e2106d08851c1aba0d7507589e48c1af67522a605c200415c617db0fed820ec14760b730fb9833cc1be60d7305558366c1c760abb04f58336c1b16088b2af992fcc2f6a0a9104e08b11297e70801071e8274c1a7a0bb50bc0837c416a221472491820caabe708012b7985e041be20b5116328851c12620e053eb982ae43f3209a1077e8214c1b5a0eecab79c7ec4428e0ef11b7f5ebce1046092305118398cf6e67cf3058682a34ef657cf384008362413a65f732c8085f9c2ef67d650bc08290415220833298985e2411926fe506ce9508abee7093d3bd9837d413ea780136b99f1cc12f97b7384e982d44d6e77d7305b98242c12620bb911798b192fae70aab072d9348adae7274506008374c12160e8b2139829043f620a9106208851c12620a7b05bd823c412a20e7b0bbd8211c19ce0817074b834e43ffa0b5506499108c18660e5d19ca509ceab660800be39c200418020de70ff3839ec15f60efb067d831041482269105b98242c1d1655b32039c37c416a22147049883ac4f41177b384e99b4cc1c420b593cd98379c1cf608470753838e43f1a0be9055a8f2c410020bf332d9956cefaca1780b2d9c7ec415220dc0bcd9c20041c7a093d3c5987e341d4e0da7073d82bec1bf60947071c83c6412fa0803043e9c2cc1cb6095b05b987dcc1d160eeb05e583aac2f6a0c59076083814428e095104788e792f167093d055a821d451f670b38400838f4ee020a230731821f41cb6095b07ad82dcc3ee60df305f982f2c1d5609f33600831648802178105dc87ec41b816d33a499934ce18020de70ff3839ec15f60ea7067d8f8ec3f1949338400830041b120e3d049e91f4c156a0875063a825f41882080307ac829ec1cf60847071c82fa4ee020a230731821f41cb6095b06ad83d6c16e61f730679837cc17e6090b05e583aac189609f3360082ee4126208d105a8829242f020bb106e051f4e10020c0104e987e341d4e0da7073d82bec14f6094706208290416320e39074c9dc0412460e633eb2820cc2f020ebb05a89874e3ee67102a0e9c5fbc5ec25ed3870a83964c8fa24cb0bbd91f22cda70e61044683a341b1a081106088ca5c14f6097b05bd833ec1cf60d7b0bbd82bec1c0e098704238231c104e0f2705d38339c102e0b97050382c1c138e092706338285c1e2e0c57064382d1c1d2e1fe719409130cbaa617ef17b09f54e1c2a636caea9c2e2413a60dd3047c822e4c526770129298208c12464e53061982b741066083d06ce839746cf66fe4a729c24f415ca0a5d18f29d44c107a0b4d04be83b341eb20842a929c2e24cb26) (ReplayFast.packedGroup 6 0xceb0575833cc1de60d8b07858f924131158a786c48274c182a083305248384c176227c6bf93d482412a95f2786c48242c1d160ecb0fb58326c69020b3107988262440ae087105248286410961f7305e583164a08e09f92b135549e17e2179332a183a22f24f089d30618ca5c16f6177b069692ef468e54127879f87ffcec4e0cfeb713c38f412065bc6bb13c2e3ccc4d562784dc82552cc4f17ff0bbf9e89ec44e7227063b83d7cb84d7227851b83c7cf84d6227847182cfcb9917c27859f9709e1c7a6103056c9600c103a089d063f98e8ce5ca41c704819dca416fa177d2de38d41ce78e0d8b067c82be419e609550585826e412615bc784b08ec44629a0c58b9e3c36246a0e0e8b04c58362c16e61f7306798372c155617bb05858316416a226910598824c412c6272111375071ef58e3b110bb987dcc1d567f6d04b1828c4ed460e04bd63c36246a0e0e8b06c582dcc19e60aab05858cb3412c66ce507029c94412a954c78400838f43ffe0b690bb487da411d20cd705bb838bc165e09af05d7821bc12de0d2d0bb7829cc642e42473ea182074113a178f0557839a4a08e56472ca3832549a8f792d1b0e8258c14620a7914b283012b28f0d8930a382dcc3ed67b8704aa5851e3f160aab1348820142eca096326165d91e16263fc6ab23c274c182a08d115a082aac1d560b730fb987dac1d762174a123c3984652e652d0bc782dec2ef60c87074b8ca04580272c1040e82274155e5047b71682d8c12c66787060a83bc4100a0e89154482aaacf0f0d8935c39ee1e16ca17653da65ae1e1b120a79241682cac14921f7305d88262c13116d87840087ffc920e0a95074a82654182a428705c082da419ae0b77071782cbc135e0baf0437825bcd15a08af069685e3c2ede4a870730901aa950f7d43040e96d14d6363faca143d721ccbf20b3eae43d6b0cc3da25e13e5287ffcb20e796b304387fdc13be0bdf3bfe910141e7d6087bf8398014171d7f078fff9cc1c1cc2670728b182074ea0567078fff9fa6c2f9a58cb0467985b4199d7307b28390c1cbd0a08cea183c7ffcb686081d22028c2b4199e3b1120005941e2efe5163040e96d0ab20f17ff2f428373a920f469b06e783b3cdd360c0d0bc7981acec0e0f2f30f65d81e129e0d4f0fff9236c119e5b43040e9481c199d7207a881825f2a40f0b89234c8393c1cee0bcf053991014124a1f9506ca83c94194a0ea506279c1acf8f662290596933ecfdf60d7d0689907ecb3f645bb390482b8cd8f60a3118bb9e2ecb3760e2105b9823249e760d3b0bbd82d4c190e0ee706c983d244c7e65a8acfdc2004105a7c41056899d446b8e31f6a0fdc2a44d4757efb840094bec1346374113648396c68ea6c7b05b9838c41d960d2b2c548f802a5f70ae30bed82dcc1cb6483b070989a4299f7080104118248c144626c9273d8280414820a91134882dcc2fb6720904169676c12820d8905c48274c1c9617db069d9c8241462717b040182e4ca3b60b530bbd8304c190e54a9056e820ccb8460dbb06ce839741be617c91fe15c5ee1c7a087d04ad87dcc17960eab062c838129cf7269105b985f6ce412082d04008302c2fb67209363d87f8414620b211d795f1ee2faa42a316005b1eeb6760a91061882644b0f60e63049198f6ab0f70d8926dd9f6ec16e60c8b07758326c2fb60d3b073885ed415c6374113648256c1ab60e131fb987dcc19e60b530fb685db474757dbb8400835ccfae61780a6ddc35f41a2659bb0571916ee2fb60b733c5d566ee127a0ca33c5d82dcc19160c9b0fcd834ec17760e7105a98364ca576177b0bf38385c9e76590104be82d649a7152bb8fff83b9c1d2e65a91df2829743f3a5c230636835743eda37babc5dc200413a60d73055d85e0410660e21279d85dec1dce0e97302d53cee18020b7b0bf383104b2020b19210d56cee1002523b06be8344c14466a3b2b1d82dcc1ae6178105a8824c41a160b0b0fb9833cc16560f3b06bc82d4c17d20d931348828cccb52177b0bf3964048435563b8485834ac2fb609313a11825e2d4770bb5060c8f9944d11523ba6ed97f6cb3b60e130491920ec1cb60b73048583b2c1a5617db04989d08cf801483b871e821f46e820b9305718d38416a55fdb840085e041ae609f305b9837cc1d960d2b07ad828646e820d791f0098f6e10020a232ced9576cab664ddb85a89672cfae555db84e982ee4186222f305025676e10020a0105489fb6ae3b73c652e115476e18020b7b1b00963aafdb70d89071e8274c3ffe0833055d83aec1376531305b987dcc19e6178906388392c1a760a8b05cd8296c1ab60b5d0ff885f2410fa0b9305a983ab415d948db87308233c179e1fff05398333c1cee080104e99700c103a098d044683634880a0e4f0fca83654194a736d23b68313c14f6097b05bd833ec1cf60d7b0bbd82bec19ce0b97050b83a5c3fce2c013f4d9666cb0b6178105a89e96c1cc6092305119adcaf4b7093d04e98e39415c60ca307519816c4cca083306be8344c1576097d05b983d641a7674a904215616e1522779b27cd83a8c80b6605b851996d3280b72665068983064176a26f2a7cdce05415c5779b84e98248c14465d9b133f82b741066083d055d94c4c1b3a0b7306388d3eabb370e3d049e82b9414ba31e504be8200c63b6087caccdc274c1ae608f305b9833cc177609bb13f25fa6e5f822ee116275ba6e1002569b05c0962b2ad37606b04a79e5aa8d370e6920758398417c217e1067082584d93608af049b8237cf2d56c9b8400838f43ffe4b1b05c082da42ed20ce9066b82ddc1c5e0b2f04d782ebc10de096f3061820742ede0a7304d2896f4b68a082f358dc2754e0d54b1bb18d838fca14a17feb18ddf294c0d659ab0400987b4703217810be6830b4105a0e310518835cc2ee608f304f982dcc3ee60cf306f9834ac1dd60c9b0bed82eec17960eab06f582e6c127609bb07ad88654d835421b849e8291c2fce36b4b60dd506c171e09a530025506e3ffe701b04ef82f7ceffa0f3f04d291012e037)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa7b05bd839ec2ef608c707938321c168e0e9719408b0041c2a0e59227a91f22f19f0e61306182074113a0aaf07349833ece9e082f0bd29c1acf8f6574f04c297b4aae9f54c70be759d3e1b1209d33b23821c41626086b0635829ac16e61f7306f987e2c1576098b059d8266c191208d3077887db4149208330bce831b2a29f1fff2f27832dcd0857e4fb3479be3abc9f0ad9040083624d0860d11058883c4417ae0c370bdb838041c6e0e69325693bf4fff20d431f0582d8c1cb60b5b05b983bcc1d960d2b043587eac809e0845050c839e2809f09d72b4783b1479e56f8f8400838f43ffe6843051a838d41a6a0ddf34d5822741cd20adf3b47991f42ef60c8705a38371c194e0e9716009f54c103e08710589829b41936099b05b9837cc1b560d9b05359a0a4d6d9768fae4b833baad1f0871137659a3e2f52628f0bdb83a3c1cbe0e3f06e799c3c2ffd628f8fff9423c1e6e0e0f04cf83b7c14fe08cf0bbf9840c113a0a7304d285efcee4a61c4a847d830c103a470f0fd282f5c15ee0f1f072783d7cce1f09a52f0a51c3e10020d890fff9943c1b020cb10558821241a1e3147053b9c1ac11ee0d8f04529b452ca1f0d8904e987ffc8c1e086506328375c1a3e0d9f05279c1ac113a1fef05af83a7c114a72e514165183e3ffe4df9065b8377c199e1fff21078269419fd420f8fff9785419fd5c0f871e8274c3ffe0dbd06e182f0c2f861fc30fe983adc1e1e085f073f82bfc3efe0acf306182074193a089d04ff87efc14e609a526fc943dcaa0642a33e3d98fde1b120dd307629eda49a9a177b0be682d1c158e0ca707349cb94c74644f52454837bc85ee17e5064a83054106a0a4905728264417620c3304bc82b7411565c23077983674169617c8a17bc362412aa0e6505b2820d414920d15077882344f34e0a0506ae826acbd120ea8a87bce1ec1c3e0c43043882c4c1b120b890696839a4e5ca63a31ee79eda411a6177b06c98321c170e0b4705638371c164e0ca7074b8b004ecee0f3904b2825542fca08352db2837bc182a0a49046483d2417ca0edd1f365d9de171277b7343b824e4108e0c47073d835ec178e0e27048387e14144a20bf06aa824541172372d35cc83d2414ba0a5110565a1de1802093d072c82d641eb208b906208246418a2381139035dede127a0a7b067d839ec15f608470ff3834e412720d19189f58ede1b9e08cf07278353c129e0b57073b82f3cc1860a73040e91a6419727d37065282c4c12ca6eb704ea82f549bf16eb785c48274cb68a3e0b072d8256c1ab60b5b05b987dcc19e60ef30695821ac3ed60bbb0bb58312c1c5609bb0fd58e9941d8a0ba522cb8255479e60833050a8213c16720b2d04a28e21c12520985323e83ac41122177b064382e1c1dce0e9707a48b0047b7d7d37862785e94e0d67c7b2b1b96d147c160e5b06ad82dcc19e61f6b05dd8312c13763a6522cb8213c130a647d0bbd9565aac6f1f95054a836541e4a1fd1311b82614c8fa177b302b588de109e6d871f058290c1a860d53072d8256c1ab60f5b05b987dcc19e60df3048583b2c1a560bbb066583aac189609f306969755c2ef67b6905aa9db5c192e0e7b06739a75c63b60d890491832cc1b3a179d041e829241aba08d1075485fc4e2f569d784b189b2418c6340f06599f0041b3a0bf9041e83574501d76d786c482e241ba64d57067382b9c1cf60d7b07838215c9eae0ca304b189b2418c60a3306599f0041866179d05fc82b743f660a4906988294c1252089128ed83d2412e27522a7abc3624127a31db0491832cc2f3a0a49046883814e2f60e990710963ac18fa4f3aaeabc3b9c1d2e4d579df28c76aeaaf0a11072782d5c1cee0dcf07678253c716e0d4f3081832e4119e0bcf040e82634e6da0a73194b825ec16f61f7b06bd85dec11f60927074b87f1c58024057049283294189e605704279b61c7c160e5b06ad82dcc19e60bbb04dd9ba5ac0af098524545015e880a3e0b072d8356c16e60cf30fb5834ec17760c4b04dd8e9948b2e084f04c29565c108a0b130fc28234c174a0d93105f5565e189e17a524545165e1b1209d322c482d8cfd2e0c95060a820cc68220a48bf4bc25542eca31dab74bc274c1c9e0b57073b8373c119e736d23b6829ec16f60e7b0bbd8339c1d2e2c0113f25725e992e1fdf3b925325e10020e3d0fff9049c14e60cc305218350cee4a0c35051a838d4126a0d35051b85fdc1e3e0edf06ef838fc1a020881058e9e49c15be6d6707309a39c1b1275e70524824a4182a08d107789585cd0520d9b05cd85e6c16e61f7306f9821ac3ed60bbb05d583aec1ad6708930ce5585e13a60ba523f3820cc1c26176504aa89d343ed608eb05b987dcc11960dcb055582a6c1d520c591fb987eb41aba0e050758821c41b3a0d2d04b18207c7db6706b3e3d82244107a26c13a9151f9e15760ebb11ac82dcc3ee6090b05e583aac18b21ff90702826e412c60d30baf3c36242f120bb104c882d94c4ca7ee730f38255464661f6ab0f3c274cddce0832bf73cfdcccd867050b773c7ffc15760ebb05b987dcc1d960d2b064d82f2c16360b9b052d829b418b20b1304a98286411da4d4706bc82d741bf209f905b182b32d1cf09d30fc58212c14960b730fb9837cc3ed60c9b0bed82e6c14b60dbb2db3892fc10655b6784e99759c42ea0c95060a8ad646f0e0e091fb95759e105a60a8b6b3c7ffcbaf20d2d2a9382e94954e0b6304b19269c3f16084b05b987dcc1d160ecb069582eec17960eab05cd8296c13120e89062c83ac417620871047883bc4103e0a192ad385f94192a2b5905ae823b41b260d79044895e9c652e0a7b05bd839ec2ef60ce7064383a5c65022c011df255e9ee0d67c7b25d385dec1dce0e971db252e9e18020b7b04fd8349cf6d20e2505ac8376418820c7505105569e1c0a0c311f008a272f34f0dd3074b8b004e3b549a786c49069c16e60e8b14cb5069e1b120dcb055582aec18b258a73f938381419d608d106798ba6414914aa786c497c9c16e61f8b055d9629cfe4e) (ReplayFast.packedGroup 6 0x8f304f982dcc3ee60cf306f983b2c1a560bbb0755826ec1eb68c0106ce820cc12460cb30bbe8dd0414320e0504188f803180309d330298374b680343093b94750061b120b89049e8274c1ba6487f0bbd82dec2ff617e723bf83d2411920e5d0524823441de245ff1d889b89c2ee608f304f987dcc19e60df3066583aac13760f5b2edf83aa41c0a0ce704198357419463741073d828cc44e60d7d064b825f414a60c32a2ffc2004d5fe0d7b0573976fc11960ccb05b987dcc12160e8b0bb9824c4428e0891054883ac42f020e2110865abfe10020c0106c397dfc16e60d73347f8851c1b160cf30585824c411220a913a919a5542f0168ff8400830041d621fb1071485e0410a22a6cafbfc242c1d16093110a3822441d627522a3bfc3624127a09d3049483b741492099105d8949fc2f92705106ce820f419ce0e7b04339e9fc18fa0d7d28ed829044d22083305b9826ec1d960d2b06798286411e60d791d8882d8c626d7a7f849e93cec12fa080906e88fc42a4ff0801072582d2c16e60ef306b9822ac762243093b949376c1006587f8bc09a1fe148251daa43fc362417120b87077383a5c8b7e3b11068482c241ae6177305b987dcc1c960ccb2edf83d2412520edd0524820f4132257c8aedfc362411920e5d0524820f411a27bf0a2dfc3624b57e08c9072e82924107a08d10778835741d5208cb05b98242c1d16093110a3822441d623dbead5fc362417120f49049483b741492083d04c882ec41b3a17c904a587dcc1a16098b04989637c428d68bf87308263418223297053d825ec16f60e7b06bd85dec1c0e0987041383c9c19ce09c7064382d1c1d2e413f2a618bd84130a25551966943249482090b068582dcc3ee60d730ff987e2c11960abb0bdd96f92827f0d8905c4820b412c60b632a2f85fbccbbe0cd50bec9df7cf07e0f49049483b741492083d04c882ec41b3a27150be498f7c1e960df3063d5e0fe1b120dd30464839741492083d046883bc41aba0add0619828cc6f7577df84e98374c3f160a4b05b9837cc17760dbb31ef83974c0a563df85c48274c1e921771076e82b14107a0c1327945977e17120e3d04e987ffc91be1f8b04258292c16e61f7306f982eec1d560b9b052d836ec9ebe4b69041a82b7419ca0833041e83d241b3a0929065982d742efa772904818280c1c060e0504f69637e12a208f11f725237ea6be0e8b04c582dcc3ee60abb04a59dd7c9ebf0d5523f25dd7e1b120b8904e9820d419ca083307a4824a4feca0a48a9afc362417124e5f25b4820d415ba0ce5041e83d241b3a0929052482644176221470be4823c4129644230fb9825441a160930a72fc362417120915068a83d24f34e08c906ae8292411a20ef107548851c11960eb105b98f6fc121668a8aa2fc2614faa5645f85c49e89c2fde2f61072c83854f6d2177b064382d1c1b8e0ca7053383a5c106a759f0446826341022329704bd87dec1af608fb05838249c3f8e47a3109f9b4b4f481759f85c491e8cb6ca1fa3079c919041e09699f86ea85f54aed1719f8400838f4146a0d35314f837542faa2c01059f83a5c1986177b353782dec134a32972da182074fc9d629fb58f82074129e0b3f04d2839a4ed1e098505d29f93c1cc23297053d825ec16f60e7b06bd85dec1e4e09c7064382d1c1d2e32813ea98207c10e20b1313e35ac7ec186329705bd85dec190e3281313e5f47eb23e08df059f829ccfade756f3cb75947e167e0a733ab78253ab23f5d6f0fe89787c11620e5705bb82e3cb43e0e76af0fde87c12ee086f3b0fda2b42ede0a73313785e3af43f7ca5350f5687e14e6756eb50fc7ffcffde0cb706879207c3ffe0cbf3cb682654172a0855072a886544e9a09bb0679823cca3d9481f860687ffc19fe0a7331378333affdf47ef070782dfcb9460c0d2bf7c5dfc14e6556ea3f7c20041b1255ef065882ac417ee0e8f06c7829cc915a71ad3af782cb4e78975ef840e93ac2abdf46ef2f779c7bc915a49ef2b919efb293df0a2d37365c7bedade46a33d5185ffc8ade596eaf77c2f5c186e17b73304828b49dfa0e36a377c2074c5de6609051692bbe10ee0d572977c29ccc4dd62efaa7783034eac65ca3072a828b4b9920dceaa77dea8c193a089d29b7824943f2a0855054a8365463fe456f353783cfc2ffe0f5f063f82294123e0d2d33699a1ace0d641d3047c9b61aa6df7d6f05e792874f6c57d6f8539965babadf0cd72d615b5be99860d3f23515d5be134a596eaab7c233cc4de177ea2b7d89bcf2df0ea53537565becbf2416eb4b7c221c41120d7b056e8315c3f65416fa4569b9bcc14a0eceb737dd9bc181e5a6ebb37d8014c4de4a6eb337c7fdc187e626f06a7569bec4de0b4eb537dd55cc76d4a6f856c9d55cc76e38b6b137c7ffc134a77af079b826bc13be0a7f073f82dfc117e6103040e822742f7e60a51f058396c1eb60b7306f983a2c13e64764bbd7c38f413a61fff211782ef4178617c30fe183adc10be083f057f82cf4157a1f7f055f9d8bc19867803040e822743f7e0e6905d29cb94c746752f1a8383a2c1316178b05b987dcc1be60dcb0555836ac1cd609cb0595831ac19764b2f2e078ca5c12f60b7b0fbd835ec2ef608fb04938321c1d2e1fc719408b004d65e0845043882c4c3f0a08d307628364c79e620bf04a2837bc192a7ff0b597d8fdc1c3d4b2f84c2837bc9a5e0b853e009ac74192a34651990534be16264ac0ba97c398476225c0f06b985dcc130a0b730fb9837bc1a5617db07558ded41c620a312d36825e2ec5f27a50bed820ec16e60cf306b98362cf006081d044e91d943f7d422f8400838f43ffe514f0bb4833a41eae0e2f059782ebc12de08af25e7839a4cb9e081d12de820bc2f4a57cf07309c1acb68957cf99c182614f6d2177b06438ca0482b14bcfbc679173cdb9e3ed10fc582dcc10d67646b6e7d973c103a089d33a782abacb9f467d30615173e105e17a5073495d3c130a46cf055782274c186329705bd85dec190e0e9719408b004f0d946cf870e9833c652e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xb3c18400b0f041702097707379d87b87830e3d04e9b47042f7a1fe3040982f4c176e0a8f049fb570482da09beeae0c303417fe0a7358e082074113a09cf043f8269411a60d3b065d82dcc1be60d7331616c706800609cee8e0c20041b12dec1064083a0416220eb7339692bbbbd830e3d6b60836f41e1e0acf4760edb04a5de09fedb60d22b4e159d6c1c36082bdc1e3e0e4f2c2183d7b0d839cc10606b7305f982094f2c8f8f5541cb60d5b07ad82dcc19e60df304858312c13e60a2d30847f30692da3797328f77306e35a0d8ece60c20041b12f0c106c0832c415620bf704079647c14ee21db6c6082dcc1cb63e0b06c7763061d1688c1040e9830c1cc2766cc460c39a41911f0c1f060830d41e7e0a73333778306fa3e0c4377a08237c169e58433e0e77d061cd272e504aa7bd06e33e5c03040e83274113ae74105e78330cd4dde741b4cf87f441cd23dfb3d52989bc18fe0ba565a082f548c1dcb41b22f82a541b2a08a505928247cd17e0d2d74209eda4cc3a5503215185dec105a096305b182e1c194e0ee720e9be50476226e2705189874c2ee5f941f920ad9043f16084b06258292c16e61f730679837cc12160e8b05dd82f2c1d560b9b052d823cc1ab60dbb66c08254411a20c314120ad0036c830d8905c4921fc122a0d15272f83d24f34e0e8b04648357416e60a49046582344cf91f241869582cac16e61f730fc58262c9cbe487ec120c38f43ffe0a030701a91041aaa0ce5243f9108c109608f10fb982e6c14b63da4d220c2e2413a6083535cc8245414664b1307a47a106100209d306e982d5419aa2f6106c2823353d021f8b04258312c14960b730fb9833cc1be6090b0745834ac17760bcb075582e6c14b608f306ad836ec762239cd04b182d8d9b02095105a8830c42f024309052087ec4ee5221470401823c4a3b6177b074b8fb941cba34212e117360610020b89071e8274c1262ab0107028224415220d3d06be85df4bb22178110a38388413420eb1279d85dec190e0b87077383a5c7b7e0f4904948de1c135a30b8cf40c3624127a0dd36a0083c1c110e0c870743839ec1af6177b057d8209c1d4e0ce7048b8345c172e0bfb06338315c2fce0d976b00afc04107a0d5d056e830cc146631e5210d93cec12fa0be90710837d410061f8d3b9482ad59102095104688e794149208f104c882ec4861238dd10a3722061002269129e582dcc1de20ea905f98332ccb661f730bb985e037e03093d06e98218c1b3a0ddd052e830cd46020b7306b982aac1cb6b3015580835f412fa08a307498294c1746696ed580c38f4ee5237410481838136603080104a882d447922587ed180c242c1d160ecb069582eecbc5a0b634a80824c486120d7904a8828647922687eca80c20041b1209d3061882a4413220a4907788851c1d629e010659820cc1d7609bb0fb9833cc1d5608f306ad85e041c424d2306be93ceb3c030e3d060985df4158a7729058c8200ca3b5d601871e8274c76220ce13713835cc2ee6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x17d7077b824bc1a3e0b1f04cf8367c2f3e1f9f052f8397cf6460c0d0527a128416be0a7344508f82d414184a18bd48275417aa3281064383a142ef638572847622861cb60b730fb5826941d0a0e69161668287be42081d052783874c6f20e9eef90d6fc4113a0a4f074f826941d0adf40fb90f5884103ae721046bbe883ce431fff499082444146e0ab706db87edcb586cb213661824db9643089d063b82d5c166e09a56a9064c863ffe8521072b85fdc161e0c8f04c7a9484113a0b8f073b8283c134a0a852c8fb54867c160f5b19fd9a1f34a430c0f245682e3b0a431fff4f10ba4842fc6d421047f7a4863ffea12106efadb043ffe0cff053982a14c4de38b6d090f70856d820a855de08373ca5de17fecf10c370c136e1fdf077f83a14b23e7f25076775887384286210fef83bfd90420ecec310f6885f4430f2f06b7aa083b443ca210bfb8263d90420e76e510c7ffd244208ff06efb2084716d9221fe10b7085a84217e364108373bf8431fb74a1082d5bb8430e3f6a10670863ffe0911072b8235c196e09b70bdbb50861d0abbc0ca10c7ffd90420a370bfb83cbc1dbe0ddf0fef838fc1d0adec0d410c3a152f81c8218542a5f058042a02106e1836dc191e8ec0d010e0084b23dc02184bfb9f030043bfc13ea682e3b7f837f250fffadf04156e0cff0539922b4134a422edbe0df53418ee68fccbe0c31bcc3d9e7c18fff822dc121e0a7f05bfaef0767820f370707826bc1dbe0e7f06bf93c8cafdd) (ReplayFast.packedGroup 1 0xfffb5a8416d20cd705bb828bc175e086f04b7b5083ad430d890fffbaa841162084904ab835dc1a1e088f0747b5083d5430d8904e987ffdee421fa50432831941bae))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 63 ||| pos 76 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 102 ||| neg 103 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 63 ||| pos 76 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 102 ||| neg 103 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 63 ||| pos 76 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 102 ||| neg 103 ||| pos 124)) (b8 : f 8 = true) (b22 : f 22 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b63 : f 63 = false) (b76 : f 76 = false) (b84 : f 84 = true) (b91 : f 91 = true) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 45, 65, 85, 90, 113, 126, 152, 169, 183, 193, 205, 207, 248] := by
    by_contra hno
    have : (neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 63 ||| pos 76 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 102 ||| neg 103 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 126 ||| 2 ^ 152 ||| 2 ^ 169 ||| 2 ^ 183 ||| 2 ^ 193 ||| 2 ^ 205 ||| 2 ^ 207 ||| 2 ^ 248).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h126 : (2 ^ 126 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h183 : (2 ^ 183 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h205 : (2 ^ 205 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h45, h65, h85, h90, h113, h126, h152, h169, h183, h193, h205, h207, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 126/2=63 by decide, show 126%2=0 by decide] at ek; simp [b63] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 183/2=91 by decide, show 183%2=1 by decide] at ek; simp [b91] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

end Packed33Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed33Bank.L1Proof : Packed33Bank.R0.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b63 : CertH5.Sinz.extAssign p w 63 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (63 : Nat) = CertH5.slot 62 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (62, true, false) (by decide)).mp ⟨i, (coord (q i) 62 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b91 : CertH5.Sinz.extAssign p w 91 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (91 : Nat) = CertH5.slot 26 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b42 b45 b56 b63 b76 b84 b91 b96 b102 b103 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)

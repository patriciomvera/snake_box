import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^562-1)/3)).log2 / 2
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


namespace Packed313Bank.R0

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(38,true,true),(35,false,false),(1,true,false),(5,false,false),(31,true,true),(59,true,true),(6,false,true),(12,false,true),(37,true,true),(42,true,true),(42,false,false),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
  (∀ z ∈ ([(38,true,false),(35,false,false),(1,true,false),(5,false,false),(31,true,true),(59,true,true),(6,false,true),(12,false,true),(37,true,true),(42,true,true),(42,false,false),(31,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (38 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed313Bank.R0

namespace Packed313Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 2348900355)))) (.fork (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866092675))))) (.fork (.fork (.fork (leaf 9866109059) (.fork (leaf 13087334531) (leaf 10939883651))) (.fork (leaf 13087367299) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (leaf 90719709601923) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))))) (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))) (.fork (leaf 78624276406403) (.fork (leaf 83022725570691) (leaf 91818818592899))))) (.fork (.fork (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 1122313))) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 79791760605864921497911300))) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 92919001325703))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 92919001325701) (.fork (leaf 92919001391241) (leaf 118482109776551452418818180)))) (.fork (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 1171471))) (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727)))) (.fork (.fork (leaf 81604190059559036492267526) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))))) (.fork (.fork (.fork (.fork (leaf 96217938911367) (leaf 113811198697607)) (.fork (leaf 120294539230241169366663302) (.fork (leaf 120295719893919480815894662) (leaf 120295719893927177397289094)))) (.fork (.fork (leaf 114910844559503) (.fork (leaf 120900256599719085723451528) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))) (.fork (.fork (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 46732801155093))) (.fork (leaf 46732801187861) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 122109330011298504329281668))))) (.fork (.fork (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 47830836371463) (leaf 47832447049751))) (.fork (leaf 47832446984199) (.fork (leaf 84022336846697872777953286) (leaf 87421443301511)))))) (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 100615582834823)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 13745439023113)))) (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 119307280507029))))) (.fork (.fork (.fork (leaf 119309428007063) (.fork (leaf 101715094446217) (leaf 119307280490633))) (.fork (leaf 119309428007061) (.fork (leaf 119309428007049) (leaf 123317222723171364021371016)))) (.fork (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 1946378251))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 3959644179)))) (.fork (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))) (.fork (.fork (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 14698127515))) (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 14698143899)))) (.fork (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 14698373275))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))))) (.fork (.fork (.fork (.fork (leaf 51129237069845) (.fork (leaf 85837127663781805736230924) (leaf 103914386186389))) (.fork (leaf 121506572230805) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 17044242358287))) (.fork (leaf 52228882915351) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))))) (.fork (.fork (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 35736342749209)))) (.fork (.fork (leaf 35736342732825) (.fork (leaf 106113677910161) (leaf 106113677893777))) (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 1351717) (leaf 29140078370853))) (.fork (leaf 55528357437477) (.fork (leaf 55528894308389) (leaf 55528894341157))))) (.fork (.fork (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412))) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))) (.fork (leaf 125905692565637) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)))))) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943))) (.fork (leaf 56628540137479) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))))) (.fork (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (.fork (leaf 127550160255335989672951942) (leaf 127550160291368085226799238))) (.fork (leaf 1384489) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))))))) (.fork (.fork (.fork (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760)))) (.fork (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 90671650296583557193433100))) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 130304812884139))) (.fork (leaf 130304812884133) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))))) (.fork (.fork (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105904783) (leaf 131403384971407))))) (.fork (.fork (.fork (leaf 105015105872015) (.fork (leaf 131404458746023) (leaf 131403384938639))) (.fork (leaf 131404458745999) (.fork (leaf 129968307114532419996565670) (leaf 1450033)))) (.fork (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737))) (.fork (leaf 106114751783057) (.fork (leaf 132504104607919) (leaf 106114751766673)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132504104607917) (leaf 106114751733905)) (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (leaf 1482805) (.fork (leaf 64324987412501) (leaf 93089501971846011145191444))))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676))) (.fork (leaf 103915996995733) (.fork (leaf 99517816152213) (leaf 134702322573477)))) (.fork (.fork (leaf 134702322573461) (.fork (leaf 103915996881045) (leaf 134702322458773))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))))) (.fork (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 1499191)) (.fork (leaf 65424633258007) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 105015642841255))) (.fork (leaf 105015642841239) (.fork (leaf 100617327796375) (leaf 105015642742935))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541)))) (.fork (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 106115288703145))) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825))))) (.fork (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645)))))) (.fork (.fork (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))))) (.fork (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (leaf 35738356146207) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985))))) (.fork (.fork (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953559225)))) (.fork (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))))) (.fork (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 1613893))) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 55531042086981))))) (.fork (.fork (.fork (leaf 125908377182341) (.fork (leaf 136617030250594996665729156) (leaf 47834058006599))) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (.fork (leaf 56630687948871) (leaf 47834057990151))) (.fork (leaf 56630687883271) (.fork (leaf 137221566992414602499211398) (leaf 57729259986953))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535120437257) (leaf 57729259970569)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 58829174317131) (.fork (leaf 138430640403998419151503498) (leaf 1679437))))) (.fork (.fork (.fork (leaf 44535388921925) (.fork (leaf 59928551710789) (leaf 42336231399437))) (.fork (leaf 59928820162629) (.fork (leaf 44535388872717) (leaf 59928551661581)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 1695823)))))) (.fork (.fork (.fork (.fork (leaf 61029271330891) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 100949364644900102929432590) (.fork (leaf 100949364644899552838074382) (leaf 131406606491791))) (.fork (leaf 139639713815582235803861190) (.fork (leaf 1712209) (leaf 44535523156041))))) (.fork (.fork (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132505178595473))) (.fork (leaf 132506252353681) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506)))) (.fork (.fork (leaf 1744981) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 65427317907539) (leaf 65426781003847))) (.fork (leaf 65426781003799) (.fork (leaf 65427317907479) (leaf 65426780905495))))) (.fork (.fork (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 103367511432038389123694614)))) (.fork (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133))) (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241)))))) (.fork (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 136904298930389)))) (.fork (.fork (leaf 123709622493337) (.fork (leaf 136904298930329) (leaf 142662397308512430458568904))) (.fork (leaf 142662397276985583665217688) (.fork (leaf 1794139) (leaf 67626206978075))))) (.fork (.fork (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 1810525)))) (.fork (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718491165))) (.fork (leaf 105181121531399715726983196) (.fork (leaf 139103322218709) (leaf 123709890928797))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103322218653) (leaf 139103053717661)) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418639)))) (.fork (.fork (leaf 52232641437727) (.fork (leaf 69825364353055) (leaf 140202833862863))) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 144476007394360208863641758))))) (.fork (.fork (.fork (leaf 123710025212121) (.fork (leaf 123710025212113) (leaf 123710025179345))) (.fork (leaf 123709890961617) (.fork (leaf 141302345441489) (leaf 145080544100153216969932960)))) (.fork (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))))) (.fork (.fork (.fork (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 7718396003) (leaf 7181459523)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 16309330147))))) (.fork (.fork (.fork (leaf 15369789635) (.fork (leaf 15504007363) (leaf 16309379299))) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 64328477483107) (leaf 57731139264581))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57731139264549) (leaf 64328745918563)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031205) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))))) (.fork (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 125909316706469))) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))))) (.fork (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985))))) (.fork (.fork (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807456308923179341512744)))) (.fork (.fork (leaf 136905372803303) (.fork (leaf 132506789404841) (leaf 136904835915945))) (.fork (leaf 136905372803301) (.fork (leaf 132506789388457) (leaf 136905372803241))))))) (.fork (.fork (.fork (.fork (.fork (leaf 147498100659037338362216648) (leaf 147497805479605312215908520)) (.fork (leaf 147498100627510491568734376) (.fork (leaf 147498100659037338361987240) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 59930162339885))) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621)))) (.fork (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 148707174052606756505026764))) (.fork (leaf 148706731317236538923385004) (.fork (leaf 148707174039094307952623788) (leaf 1957999)))))) (.fork (.fork (.fork (.fork (leaf 69826438291535) (leaf 61029808201775)) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834670) (leaf 140203907735783)))) (.fork (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759))) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 149311194236051052899713198))))) (.fork (.fork (.fork (leaf 149311710744885116767158446) (.fork (leaf 132507192107241) (leaf 132507192107217))) (.fork (leaf 132507192074449) (.fork (leaf 132507057856721) (leaf 141303419347153)))) (.fork (.fork (leaf 141303419314385) (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112))) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))))) (.fork (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329300533)))) (.fork (.fork (leaf 112434676543674628493180980) (.fork (leaf 136905641074869) (leaf 139104664461493))) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076)))))) (.fork (.fork (.fork (.fork (leaf 151124878140404171691163828) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (leaf 65427854778423) (.fork (leaf 140204444672183) (leaf 151729562424653919393988822))))) (.fork (.fork (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 66528440393785))) (.fork (leaf 66528306077753) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 136905775456473))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905775325369) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))) (.fork (leaf 8389615723) (.fork (leaf 8389615707) (leaf 8389615675))))) (.fork (.fork (.fork (leaf 8523833435) (.fork (leaf 8523833403) (leaf 8255332459))) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907)))) (.fork (.fork (leaf 8255266875) (.fork (leaf 8255135803) (leaf 935920755438411884356153589818))) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599019)))))) (.fork (.fork (.fork (.fork (leaf 16980598971) (.fork (leaf 17114816699) (leaf 16846315739))) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))) (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))) (.fork (leaf 68727732019293) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))))) (.fork (.fork (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 70927023825015) (leaf 115457138711701987074490430))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578824415))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 70927023808577) (leaf 70926889590849)))) (.fork (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224686273))) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 141303419248833))))) (.fork (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4210951) (leaf 4260103)))))) (.fork (.fork (.fork (.fork (leaf 4276487) (leaf 4227337)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))) (.fork (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4325657))))) (.fork (.fork (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4292895))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4358437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260135) (leaf 4309287)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))) (.fork (leaf 4292907) (.fork (leaf 4227373) (leaf 4243757))))) (.fork (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))) (.fork (leaf 4210995) (.fork (leaf 4243763) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (.fork (leaf 4358451) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4358453)))))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4358455) (leaf 4292929)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4309321))) (.fork (leaf 4342089) (.fork (leaf 4227405) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4292941) (.fork (leaf 4211023) (leaf 4260175))) (.fork (leaf 4292943) (.fork (leaf 4211027) (leaf 4243795)))) (.fork (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4342099))) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342101) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4325719)))) (.fork (.fork (leaf 4342103) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227429))) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4276583)))) (.fork (.fork (leaf 4227433) (.fork (leaf 4309353) (leaf 4227437))) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4227445)))))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523))) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989))))) (.fork (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4596271) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4424073) (leaf 4407695)))) (.fork (.fork (leaf 4456847) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))))) (.fork (.fork (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))) (.fork (.fork (.fork (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))) (.fork (leaf 4440477) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))))) (.fork (.fork (.fork (leaf 4571561) (.fork (leaf 4407723) (leaf 4440491))) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4473267))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4407743))) (.fork (leaf 4456895) (.fork (leaf 4555199) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517)))) (.fork (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4407755))) (.fork (leaf 4489675) (.fork (leaf 4407759) (leaf 4456911)))))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4522451)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4424153)))) (.fork (.fork (leaf 4473305) (.fork (leaf 4522457) (leaf 4424157))) (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4456927))))) (.fork (.fork (.fork (leaf 4538847) (.fork (leaf 4424161) (leaf 4456929))) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424169))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506089) (leaf 4588009)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177))) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))))) (.fork (.fork (.fork (leaf 4555249) (.fork (leaf 4424181) (leaf 4440565))) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4555257) (leaf 4407803))) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))))) (.fork (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235))) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12214255627))) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 14227767307) (.fork (leaf 1794059) (leaf 1138779))) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))))) (.fork (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091)))) (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016)))))) (.fork (.fork (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 95667175669776)))) (.fork (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760))) (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144))))) (.fork (.fork (.fork (leaf 109960827043856) (.fork (leaf 116557896908816) (leaf 9664421904))) (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 9664552976)))) (.fork (.fork (leaf 15771762704) (.fork (leaf 131951059927056) (leaf 9664618512))) (.fork (leaf 16308633616) (.fork (leaf 10200743955) (leaf 10201751576))))))) (.fork (.fork (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851)))) (.fork (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876))) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))))) (.fork (.fork (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 14227767315)))))) (.fork (.fork (.fork (.fork (leaf 14228283476) (.fork (leaf 745491) (leaf 1794067))) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987)))) (.fork (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))))) (.fork (.fork (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536))) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 116558433779736) (.fork (leaf 10201292824) (leaf 14698086424))) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))))) (.fork (.fork (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160))) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 12080021539) (leaf 12214255651))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))))) (.fork (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 14227767331) (leaf 14228414548))) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))))) (.fork (.fork (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))))))) (.fork (.fork (.fork (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520)))) (.fork (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (leaf 109962437656616) (.fork (leaf 116559507521576) (leaf 11275034664))))) (.fork (.fork (.fork (leaf 14698217512) (.fork (leaf 123156577386536) (leaf 11275165736))) (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272)))) (.fork (.fork (leaf 16308830248) (.fork (leaf 95669054717996) (leaf 11543207980))) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076)))))) (.fork (.fork (.fork (.fork (leaf 11543470124) (leaf 123156845821996)) (.fork (leaf 11543601196) (.fork (leaf 131952938975276) (leaf 11543666732)))) (.fork (.fork (leaf 11677425710) (.fork (leaf 109962840309806) (leaf 116559910174766))) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 131953073193006))))) (.fork (.fork (.fork (leaf 11677884462) (.fork (leaf 100067638165556) (leaf 12080078900))) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 109963242962996) (.fork (leaf 116560312827956) (leaf 12080341044))) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772057652) (leaf 131953475846196)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478))) (.fork (leaf 109963377180726) (.fork (leaf 116560447045686) (leaf 12214558774))))) (.fork (.fork (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 131953610063926))) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923)))) (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 14227767355)))))) (.fork (.fork (.fork (.fork (leaf 14228611156) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376))))) (.fork (.fork (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))) (.fork (.fork (.fork (leaf 116561655005256) (.fork (leaf 13422518344) (leaf 14698479688))) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512)))) (.fork (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 14227824724) (.fork (leaf 123159530176596) (leaf 14227955796)))))) (.fork (.fork (.fork (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740))) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635)))) (.fork (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339))) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171))))) (.fork (.fork (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 15033262176))) (.fork (leaf 15772418144) (.fork (leaf 131956428636256) (leaf 15033327712)))) (.fork (.fork (leaf 16309289056) (.fork (leaf 16107044971) (leaf 16108052592))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16107069552))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309420144) (leaf 113)) (.fork (leaf 97) (.fork (leaf 17) (leaf 738254851)))) (.fork (.fork (leaf 2348867587) (.fork (leaf 13087318147) (leaf 10939850883))) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 109410601984131))))) (.fork (.fork (.fork (leaf 118482109704489460334379140) (.fork (leaf 118482109776547054372307076) (leaf 118482109776551452888604806))) (.fork (leaf 25840603750407) (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044590043146)))) (.fork (.fork (leaf 113811198713999) (.fork (leaf 113810124955783) (leaf 113811198828687))) (.fork (leaf 97316511015049) (.fork (leaf 119307280507017) (leaf 2080595979)))))) (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915343)) (.fork (leaf 123708011454623) (.fork (leaf 123708011454621) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (.fork (leaf 125906229436549) (leaf 26940786663461))) (.fork (leaf 22542605918217) (.fork (leaf 92919941079177) (leaf 128104447402121))))) (.fork (.fork (.fork (leaf 24741897609229) (.fork (leaf 59926403964965) (leaf 33538124849165))) (.fork (leaf 59927477723173) (.fork (leaf 91277957943849737030778894) (leaf 96218744414351)))) (.fork (.fork (leaf 64324987297813) (.fork (leaf 131781917195880447467618452) (leaf 65424633159703))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 135802505322675) (leaf 135802505322663))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 136902151184567)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 12953559217)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 124808731320451) (.fork (leaf 97926681115941660810297348) (leaf 136617030286625992909299906))))) (.fork (.fork (.fork (leaf 136616439954784637960077444) (.fork (leaf 1630279) (leaf 56629748359175))) (.fork (leaf 98531217785703672605851654) (.fork (leaf 127007486173319) (leaf 137220976660575446774595718)))) (.fork (.fork (leaf 99740291233317385788735498) (.fork (leaf 51132727140365) (leaf 100344827939107644646129676))) (.fork (leaf 101553901350691461298454544) (.fork (leaf 64327672045651) (leaf 51132995624981)))))) (.fork (.fork (.fork (.fork (leaf 64327135158341) (leaf 64327135158293)) (.fork (leaf 121510599237829) (.fork (leaf 134705007239381) (leaf 121510599237781)))) (.fork (.fork (leaf 141453323896928613806145684) (.fork (leaf 143871470702081848601379020) (leaf 69825364418591))) (.fork (leaf 105785658228184424664121374) (.fork (leaf 6778806339) (leaf 7181492323))))) (.fork (.fork (.fork (leaf 6913024035) (.fork (leaf 15369789603) (leaf 16309346531))) (.fork (leaf 15504007331) (.fork (leaf 59930430972003) (leaf 64328209031237)))) (.fork (.fork (leaf 55531981545509) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628))) (.fork (leaf 65427854876743) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110621361578709332567834702) (leaf 64328208916533)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 69826975031351) (leaf 136905775440055))) (.fork (leaf 140204310323383) (.fork (leaf 151729562420147570182111414) (leaf 136905775554777))))) (.fork (.fork (.fork (leaf 136904835801273) (.fork (leaf 152334099125940578019901624) (leaf 8523833451))) (.fork (leaf 70927023825007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 140204578889919) (.fork (leaf 4260111) (leaf 4260119))) (.fork (leaf 4276505) (.fork (leaf 4325659) (leaf 4210983)))))) (.fork (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4211015) (.fork (leaf 4276553) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227409))) (.fork (leaf 4292945) (.fork (leaf 4211039) (leaf 4260191))))) (.fork (.fork (.fork (leaf 4292959) (.fork (leaf 4243829) (leaf 4456841))) (.fork (leaf 4473225) (.fork (leaf 4538767) (leaf 4489629)))) (.fork (.fork (leaf 4522397) (.fork (leaf 4506029) (leaf 4473269))) (.fork (leaf 4489663) (.fork (leaf 4506059) (leaf 4473299))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473301) (leaf 4456921)) (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4456937)))) (.fork (.fork (leaf 4473321) (.fork (leaf 4555247) (leaf 4473335))) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))))) (.fork (.fork (.fork (leaf 1532043) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (leaf 113259361976336) (.fork (leaf 11678146606) (leaf 13825064979)))) (.fork (.fork (leaf 13825630286) (.fork (leaf 113259898847256) (leaf 11544059948))) (.fork (leaf 11678277678) (.fork (leaf 13825064995) (leaf 13825761358)))))) (.fork (.fork (.fork (.fork (leaf 1925283) (.fork (leaf 113260972589096) (leaf 113261241024556))) (.fork (leaf 16308863020) (.fork (leaf 13087653934) (leaf 113261375242286)))) (.fork (.fork (leaf 11677687854) (.fork (leaf 113261777895476) (leaf 113261912113206))) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 13825065027))))) (.fork (.fork (.fork (leaf 13826023502) (.fork (leaf 113263120072776) (leaf 116562057658446))) (.fork (leaf 13825171534) (.fork (leaf 14698528846) (leaf 123159127523406)))) (.fork (.fork (leaf 13825302606) (.fork (leaf 15772270670) (leaf 131955220676686))) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 1990875))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [2, 32] (by decide)), ⟨(m.upC 0 0 [4, 8] (by decide)), (m.upC 0 0 [4, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [4, 32] (by decide)), ⟨(m.upC 0 0 [8, 16] (by decide)), (m.upC 0 0 [8, 32] (by decide))⟩⟩, ⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.upC 0 1 [1, 2] (by decide)), (m.upC 0 1 [1, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [2, 8] (by decide)), ⟨(m.upC 0 1 [2, 32] (by decide)), (m.upC 0 1 [4, 16] (by decide))⟩⟩, ⟨(m.upC 0 1 [4, 32] (by decide)), ⟨(m.upC 0 1 [16, 32] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)), ⟨(m.upC 1 1 [0, 3, 17] (by decide)), (m.upC 1 1 [0, 3, 33] (by decide))⟩⟩, ⟨(m.upC 1 1 [0, 9, 17] (by decide)), ⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)), (m.sepC 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 2 0 [3, 0, 6] (by decide)), (m.upC 2 0 [3, 0, 10] (by decide))⟩, ⟨(m.upC 2 0 [3, 0, 18] (by decide)), ⟨(m.upC 2 0 [0, 6, 10] (by decide)), (m.upC 2 0 [0, 6, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 10, 18] (by decide)), ⟨(m.upC 2 0 [0, 18, 34] (by decide)), (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))⟩⟩, ⟨(m.upC 2 1 [3, 0, 6] (by decide)), ⟨(m.upC 2 1 [0, 6, 10] (by decide)), (m.upC 2 1 [0, 6, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)), ⟨(m.upC 2 1 [0, 10, 18] (by decide)), (m.sepC 3 (by decide))⟩⟩, ⟨(m.upC 3 0 [2, 11, 19] (by decide)), ⟨(m.upC 3 0 [2, 11, 35] (by decide)), (m.upC 3 0 [2, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)), ⟨(m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)), (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩, ⟨(m.upC 3 1 [2, 7, 11] (by decide)), ⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 3 1 [2, 11, 19] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩, ⟨(m.upC 3 1 [1, 11, 19] (by decide)), ⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 4 (by decide)), ⟨(m.upC 4 0 [5, 0, 12] (by decide)), (m.upC 4 0 [6, 0, 12] (by decide))⟩⟩, ⟨(m.upC 4 0 [0, 12, 20] (by decide)), ⟨(m.upC 4 0 [0, 12, 36] (by decide)), (m.upC 4 1 [6, 0, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)), ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), (m.sepC 6 (by decide))⟩⟩, ⟨(m.upC 6 0 [2, 14, 38] (by decide)), ⟨(m.upC 6 0 [2, 22, 38] (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), ⟨(m.upC 6 1 [7, 2, 14] (by decide)), (m.upC 6 1 [7, 2, 22] (by decide))⟩⟩, ⟨(m.upC 6 1 [7, 2, 38] (by decide)), ⟨(m.upC 6 1 [7, 14, 22] (by decide)), (m.upC 6 1 [7, 14, 38] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 6 1 [2, 14, 22] (by decide)), (m.upC 6 1 [2, 22, 38] (by decide))⟩, ⟨(m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)), ⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)), (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 1 [6, 23, 39] (by decide)), ⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), (m.sepC 8 (by decide))⟩⟩, ⟨(m.upC 8 0 [9, 12, 0] (by decide)), ⟨(m.upC 8 0 [10, 12, 0] (by decide)), (m.upC 8 0 [12, 0, 24] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 8 0 [12, 0, 40] (by decide)), ⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩⟩, ⟨(m.upC 8 1 [12, 0, 24] (by decide)), ⟨(m.upC 8 1 [12, 0, 40] (by decide)), (m.sepC 9 (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)), ⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩⟩, ⟨(m.upC 9 0 [13, 25, 41] (by decide)), ⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)), (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)), (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩, ⟨(m.upC 9 1 [11, 13, 1] (by decide)), ⟨(m.upC 9 1 [11, 13, 25] (by decide)), (m.upC 9 1 [11, 13, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)), ⟨(m.upC 9 1 [11, 1, 41] (by decide)), (m.upC 9 1 [11, 25, 41] (by decide))⟩⟩, ⟨(m.upC 9 1 [13, 1, 25] (by decide)), ⟨(m.upC 9 1 [13, 1, 41] (by decide)), (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 10 (by decide)), ⟨(m.upC 10 0 [11, 14, 2] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩⟩, ⟨(m.upC 10 0 [11, 14, 42] (by decide)), ⟨(m.upC 10 0 [11, 2, 26] (by decide)), (m.upC 10 0 [11, 2, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)), ⟨(m.upC 10 0 [14, 2, 42] (by decide)), (m.upC 10 0 [14, 26, 42] (by decide))⟩⟩, ⟨(m.upC 10 0 [2, 26, 42] (by decide)), ⟨(m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)), (m.upC 10 1 [11, 14, 2] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)), (m.upC 10 1 [11, 2, 26] (by decide))⟩, ⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)), ⟨(m.sepC 11 (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), ⟨(m.upC 11 1 [10, 9, 3] (by decide)), (m.upC 11 1 [10, 9, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [10, 27, 43] (by decide)), ⟨(m.upC 11 1 [9, 3, 27] (by decide)), (m.upC 11 1 [9, 3, 43] (by decide))⟩⟩, ⟨(m.upC 11 1 [9, 27, 43] (by decide)), ⟨(m.upC 11 1 [3, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), ⟨(m.pinC 12 0 (by decide)), (m.upC 12 0 [13, 4] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 12 0 [13, 28] (by decide)), (m.upC 12 0 [13, 44] (by decide))⟩, ⟨(m.upC 12 0 [14, 28] (by decide)), ⟨(m.upC 12 0 [14, 44] (by decide)), (m.upC 12 0 [8, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [8, 44] (by decide)), ⟨(m.upC 12 0 [4, 28] (by decide)), (m.upC 12 0 [4, 44] (by decide))⟩⟩, ⟨(m.upC 12 0 [28, 44] (by decide)), ⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [13, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [13, 8] (by decide)), ⟨(m.upC 12 1 [13, 28] (by decide)), (m.upC 12 1 [13, 44] (by decide))⟩⟩, ⟨(m.upC 12 1 [14, 8] (by decide)), ⟨(m.upC 12 1 [14, 28] (by decide)), (m.upC 12 1 [14, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [8, 28] (by decide)), ⟨(m.upC 12 1 [8, 44] (by decide)), (m.upC 12 1 [28, 44] (by decide))⟩⟩, ⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), ⟨(m.sepC 13 (by decide)), (m.upC 13 0 [12, 9, 5] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 13 0 [12, 9, 45] (by decide)), ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.upC 13 1 [12, 9, 29] (by decide))⟩⟩, ⟨(m.upC 13 1 [12, 9, 45] (by decide)), ⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 14 (by decide)), ⟨(m.upC 14 0 [15, 12, 10] (by decide)), (m.upC 14 0 [12, 10, 6] (by decide))⟩⟩, ⟨(m.upC 14 0 [12, 10, 46] (by decide)), ⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), (m.upC 14 1 [12, 10, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 1 [12, 10, 30] (by decide)), ⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 6, 30] (by decide))⟩⟩, ⟨(m.upC 14 1 [12, 6, 46] (by decide)), ⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.upC 15 0 [14, 11, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)), ⟨(m.upC 15 1 [14, 7, 31] (by decide)), (m.upC 15 1 [13, 7, 31] (by decide))⟩⟩, ⟨(m.upC 15 1 [11, 7, 31] (by decide)), ⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.sepC 16 (by decide)), (m.upC 16 0 [17, 0, 48] (by decide))⟩, ⟨(m.upC 16 0 [18, 0, 48] (by decide)), ⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 1 [18, 0, 48] (by decide)), ⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩⟩, ⟨(m.upC 17 0 [19, 21, 49] (by decide)), ⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.upC 17 0 [21, 25, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)), ⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩⟩, ⟨(m.upC 17 1 [19, 21, 25] (by decide)), ⟨(m.upC 17 1 [19, 21, 1] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)), ⟨(m.upC 17 1 [19, 25, 49] (by decide)), (m.upC 17 1 [19, 1, 49] (by decide))⟩⟩, ⟨(m.upC 17 1 [21, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 22, 26] (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 2] (by decide)), ⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.upC 18 0 [19, 26, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 26, 50] (by decide)), ⟨(m.upC 18 0 [19, 2, 50] (by decide)), (m.upC 18 0 [22, 26, 2] (by decide))⟩⟩, ⟨(m.upC 18 0 [26, 2, 50] (by decide)), ⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)), (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), ⟨(m.upC 18 1 [19, 22, 26] (by decide)), (m.upC 18 1 [19, 22, 2] (by decide))⟩⟩, ⟨(m.upC 18 1 [19, 22, 50] (by decide)), ⟨(m.upC 18 1 [19, 26, 2] (by decide)), (m.upC 18 1 [19, 26, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [19, 2, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩, ⟨(m.sepC 19 (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), ⟨(m.upC 19 1 [18, 17, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩, ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), ⟨(m.sepC 21 (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [20, 29, 53] (by decide))⟩⟩, ⟨(m.upC 21 1 [17, 29, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), ⟨(m.sepC 22 (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩, ⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), ⟨(m.upC 22 1 [20, 30, 6] (by decide)), (m.upC 22 1 [20, 6, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [18, 30, 6] (by decide)), ⟨(m.upC 22 1 [18, 30, 54] (by decide)), (m.upC 22 1 [18, 6, 54] (by decide))⟩⟩, ⟨(m.upC 22 1 [30, 6, 54] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), (m.sepC 23 (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)), ⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩⟩, ⟨(m.upC 23 1 [22, 31, 7] (by decide)), ⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [21, 31, 7] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 23 1 [21, 31, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [19, 31, 55] (by decide)), ⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))⟩⟩, ⟨(m.sepC 25 (by decide)), ⟨(m.upC 25 0 [24, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩, ⟨(m.upC 25 1 [24, 29, 9] (by decide)), ⟨(m.upC 25 1 [24, 17, 9] (by decide)), (m.upC 25 1 [24, 17, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 25 1 [24, 9, 57] (by decide)), ⟨(m.upC 25 1 [29, 17, 9] (by decide)), (m.upC 25 1 [17, 9, 57] (by decide))⟩⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩, ⟨(m.upC 26 0 [24, 10, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.upC 26 1 [24, 30, 18] (by decide))⟩⟩, ⟨(m.upC 26 1 [24, 30, 10] (by decide)), ⟨(m.upC 26 1 [24, 18, 10] (by decide)), (m.upC 26 1 [30, 18, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩, ⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 27 (by decide)), ⟨(m.upC 27 0 [26, 25, 31] (by decide)), (m.upC 27 0 [26, 31, 19] (by decide))⟩⟩, ⟨(m.upC 27 0 [26, 31, 59] (by decide)), ⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 11] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 27 0 [25, 31, 59] (by decide)), (m.upC 27 0 [31, 19, 11] (by decide))⟩, ⟨(m.upC 27 0 [31, 19, 59] (by decide)), ⟨(m.upC 27 0 [31, 11, 59] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [26, 31, 19] (by decide)), ⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩⟩, ⟨(m.upC 27 1 [25, 31, 11] (by decide)), ⟨(m.upC 27 1 [25, 31, 59] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [31, 19, 59] (by decide)), ⟨(m.upC 27 1 [31, 11, 59] (by decide)), (m.sepC 28 (by decide))⟩⟩, ⟨(m.upC 28 0 [29, 12, 60] (by decide)), ⟨(m.upC 28 0 [30, 12, 60] (by decide)), (m.upC 28 0 [24, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 0 [20, 12, 60] (by decide)), ⟨(m.upC 28 1 [29, 12, 60] (by decide)), (m.upC 28 1 [30, 12, 60] (by decide))⟩⟩, ⟨(m.upC 28 1 [20, 12, 60] (by decide)), ⟨(m.sepC 29 (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)), ⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩⟩, ⟨(m.upC 29 0 [31, 21, 61] (by decide)), ⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 25, 61] (by decide)), ⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.upC 29 1 [31, 21, 61] (by decide))⟩⟩, ⟨(m.upC 29 1 [31, 13, 61] (by decide)), ⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [31, 26, 22] (by decide)), ⟨(m.upC 30 0 [31, 26, 14] (by decide)), (m.upC 30 0 [31, 26, 62] (by decide))⟩⟩, ⟨(m.upC 30 0 [31, 22, 14] (by decide)), ⟨(m.upC 30 1 [31, 26, 22] (by decide)), (m.upC 30 1 [31, 26, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)), ⟨(m.upC 30 1 [31, 22, 14] (by decide)), (m.upC 30 1 [31, 22, 62] (by decide))⟩⟩, ⟨(m.upC 30 1 [31, 14, 62] (by decide)), ⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), (m.upC 31 0 [30, 29] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 31 0 [30, 27] (by decide)), (m.upC 31 0 [30, 23] (by decide))⟩, ⟨(m.upC 31 0 [30, 15] (by decide)), ⟨(m.upC 31 0 [30, 63] (by decide)), (m.upC 31 0 [29, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [29, 23] (by decide)), ⟨(m.upC 31 0 [29, 15] (by decide)), (m.upC 31 0 [29, 63] (by decide))⟩⟩, ⟨(m.upC 31 0 [27, 63] (by decide)), ⟨(m.upC 31 0 [23, 15] (by decide)), (m.upC 31 0 [23, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [15, 63] (by decide)), ⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 29] (by decide))⟩⟩, ⟨(m.upC 31 1 [30, 27] (by decide)), ⟨(m.upC 31 1 [30, 23] (by decide)), (m.upC 31 1 [29, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [29, 63] (by decide)), ⟨(m.upC 31 1 [27, 23] (by decide)), (m.upC 31 1 [27, 15] (by decide))⟩⟩, ⟨(m.upC 31 1 [27, 63] (by decide)), ⟨(m.upC 31 1 [23, 15] (by decide)), (m.upC 31 1 [23, 63] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 1 [15, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))⟩, ⟨(m.sepC 32 (by decide)), ⟨(m.upC 32 0 [33, 48, 0] (by decide)), (m.upC 32 0 [34, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 0 [36, 48, 0] (by decide)), ⟨(m.upC 32 0 [40, 48, 0] (by decide)), (m.sepC 33 (by decide))⟩⟩, ⟨(m.upC 33 0 [35, 37, 41] (by decide)), ⟨(m.upC 33 0 [35, 37, 49] (by decide)), (m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)), ⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩⟩, ⟨(m.upC 34 0 [35, 38, 50] (by decide)), ⟨(m.upC 34 0 [35, 38, 2] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 42, 2] (by decide)), ⟨(m.upC 34 0 [38, 42, 50] (by decide)), (m.upC 34 0 [38, 42, 2] (by decide))⟩⟩, ⟨(m.upC 34 0 [42, 50, 2] (by decide)), ⟨(m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)), (m.upC 35 0 [34, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 35 0 [33, 39, 3] (by decide)), (m.upC 35 0 [33, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩, ⟨(m.upC 36 0 [37, 38, 52] (by decide)), ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)), ⟨(m.upC 37 0 [36, 33, 53] (by decide)), (m.upC 37 0 [36, 33, 5] (by decide))⟩⟩, ⟨(m.upC 37 0 [39, 33, 53] (by decide)), ⟨(m.upC 37 0 [39, 33, 5] (by decide)), (m.upC 37 0 [33, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))⟩⟩, ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 38 0 [36, 46, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), ⟨(m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)), (m.upC 38 1 [46, 54, 6] (by decide))⟩⟩, ⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), ⟨(m.sepC 39 (by decide)), (m.upC 39 0 [38, 37, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [38, 47, 55] (by decide)), ⟨(m.upC 39 1 [38, 47, 7] (by decide)), (m.upC 39 1 [38, 55, 7] (by decide))⟩⟩, ⟨(m.upC 39 1 [47, 55, 7] (by decide)), ⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 41 (by decide)), ⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩, ⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 41 1 [45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), ⟨(m.upC 42 0 [40, 46, 58] (by decide)), (m.upC 42 0 [40, 34, 58] (by decide))⟩⟩, ⟨(m.upC 42 0 [40, 58, 10] (by decide)), ⟨(m.upC 42 0 [46, 58, 10] (by decide)), (m.upC 42 0 [34, 58, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩, ⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), ⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 43 (by decide)), ⟨(m.upC 43 0 [42, 41, 35] (by decide)), (m.upC 43 0 [42, 41, 59] (by decide))⟩⟩, ⟨(m.upC 43 0 [42, 41, 11] (by decide)), ⟨(m.upC 43 0 [42, 35, 59] (by decide)), (m.upC 43 0 [42, 35, 11] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)), (m.upC 43 0 [41, 35, 59] (by decide))⟩, ⟨(m.upC 43 0 [41, 59, 11] (by decide)), ⟨(m.upC 43 0 [35, 59, 11] (by decide)), (m.upC 43 1 [41, 47, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)), ⟨(m.upC 43 1 [47, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩, ⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)), ⟨(m.sepC 44 (by decide)), (m.upC 44 0 [45, 60, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 44 0 [46, 60, 12] (by decide)), ⟨(m.upC 44 0 [40, 60, 12] (by decide)), (m.upC 44 0 [36, 60, 12] (by decide))⟩⟩, ⟨(m.upC 44 1 [45, 60, 12] (by decide)), ⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)), ⟨(m.upC 45 0 [41, 37, 13] (by decide)), (m.upC 45 0 [37, 61, 13] (by decide))⟩⟩, ⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), ⟨(m.upC 45 1 [47, 41, 61] (by decide)), (m.upC 45 1 [47, 41, 13] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)), (m.upC 45 1 [41, 61, 13] (by decide))⟩, ⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), ⟨(m.sepC 46 (by decide)), (m.upC 46 0 [42, 38, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 0 [42, 38, 14] (by decide)), ⟨(m.upC 46 0 [38, 62, 14] (by decide)), (m.upC 46 1 [47, 38, 62] (by decide))⟩⟩, ⟨(m.upC 46 1 [47, 38, 14] (by decide)), ⟨(m.upC 46 1 [47, 62, 14] (by decide)), (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 47 1 [46, 45, 43] (by decide)), ⟨(m.upC 47 1 [46, 45, 39] (by decide)), (m.upC 47 1 [46, 43, 39] (by decide))⟩⟩, ⟨(m.upC 47 1 [45, 43, 39] (by decide)), ⟨(m.upC 47 1 [43, 39, 63] (by decide)), (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩, ⟨(m.pinC 48 0 (by decide)), ⟨(m.pinC 48 1 (by decide)), (m.upC 48 0 [49, 50] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 0 [49, 52] (by decide)), ⟨(m.upC 48 0 [49, 56] (by decide)), (m.upC 48 0 [50, 56] (by decide))⟩⟩, ⟨(m.upC 48 0 [50, 32] (by decide)), ⟨(m.upC 48 0 [52, 56] (by decide)), (m.upC 48 0 [52, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [56, 32] (by decide)), ⟨(m.upC 48 0 [56, 16] (by decide)), (m.upC 48 0 [32, 16] (by decide))⟩⟩, ⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [49, 32] (by decide)), ⟨(m.upC 48 1 [50, 32] (by decide)), (m.upC 48 1 [52, 56] (by decide))⟩⟩, ⟨(m.upC 48 1 [52, 32] (by decide)), ⟨(m.upC 48 1 [52, 16] (by decide)), (m.upC 48 1 [56, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [56, 16] (by decide)), ⟨(m.upC 48 1 [32, 16] (by decide)), (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩, ⟨(m.sepC 49 (by decide)), ⟨(m.upC 49 0 [48, 51, 57] (by decide)), (m.upC 49 0 [48, 51, 33] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 49 0 [48, 51, 17] (by decide)), (m.upC 49 0 [48, 53, 57] (by decide))⟩, ⟨(m.upC 49 0 [48, 53, 17] (by decide)), ⟨(m.upC 49 0 [48, 57, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)), ⟨(m.upC 49 1 [48, 51, 57] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 51, 17] (by decide)), ⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)), ⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 33, 17] (by decide))⟩⟩, ⟨(m.sepC 50 (by decide)), ⟨(m.upC 50 0 [51, 48, 54] (by decide)), (m.upC 50 0 [51, 48, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [51, 48, 34] (by decide)), ⟨(m.upC 50 0 [51, 48, 18] (by decide)), (m.upC 50 0 [48, 54, 58] (by decide))⟩⟩, ⟨(m.upC 50 0 [48, 58, 18] (by decide)), ⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 1 [51, 48, 54] (by decide)), (m.upC 50 1 [51, 48, 58] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 34] (by decide)), ⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 54, 18] (by decide)), ⟨(m.upC 50 1 [48, 58, 34] (by decide)), (m.upC 50 1 [48, 58, 18] (by decide))⟩⟩, ⟨(m.sepC 51 (by decide)), ⟨(m.upC 51 0 [50, 59, 35] (by decide)), (m.upC 51 0 [50, 59, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [50, 35, 19] (by decide)), ⟨(m.upC 51 0 [49, 59, 35] (by decide)), (m.upC 51 0 [49, 59, 19] (by decide))⟩⟩, ⟨(m.upC 51 0 [49, 35, 19] (by decide)), ⟨(m.upC 51 0 [59, 35, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)), ⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [50, 59, 19] (by decide))⟩⟩, ⟨(m.upC 51 1 [49, 55, 59] (by decide)), ⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩, ⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), ⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)), (m.sepC 52 (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 0 [53, 48, 60] (by decide)), ⟨(m.upC 52 0 [54, 48, 60] (by decide)), (m.upC 52 0 [48, 60, 36] (by decide))⟩⟩, ⟨(m.upC 52 0 [48, 60, 20] (by decide)), ⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 53 (by decide)), ⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩⟩, ⟨(m.upC 53 0 [61, 37, 21] (by decide)), ⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)), ⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩, ⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 54 0 [50, 62, 38] (by decide)), (m.upC 54 0 [50, 38, 22] (by decide))⟩, ⟨(m.upC 54 0 [62, 38, 22] (by decide)), ⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 50, 38] (by decide)), ⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩⟩, ⟨(m.upC 54 1 [55, 62, 22] (by decide)), ⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), ⟨(m.upC 55 1 [54, 53, 51] (by decide)), (m.upC 55 1 [54, 53, 39] (by decide))⟩⟩, ⟨(m.upC 55 1 [54, 51, 39] (by decide)), ⟨(m.upC 55 1 [53, 51, 39] (by decide)), (m.upC 55 1 [53, 63, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [51, 63, 39] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩, ⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)), ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 56 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 56 0 [57, 60, 48] (by decide)), (m.upC 56 0 [58, 60, 48] (by decide))⟩, ⟨(m.upC 56 0 [60, 48, 40] (by decide)), ⟨(m.upC 56 0 [60, 48, 24] (by decide)), (m.upC 56 1 [57, 60, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 1 [58, 60, 48] (by decide)), ⟨(m.upC 56 1 [60, 48, 40] (by decide)), (m.upC 56 1 [60, 48, 24] (by decide))⟩⟩, ⟨(m.sepC 57 (by decide)), ⟨(m.upC 57 0 [59, 61, 49] (by decide)), (m.upC 57 0 [59, 61, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [59, 61, 25] (by decide)), ⟨(m.upC 57 0 [59, 49, 41] (by decide)), (m.upC 57 0 [59, 49, 25] (by decide))⟩⟩, ⟨(m.upC 57 0 [59, 41, 25] (by decide)), ⟨(m.upC 57 0 [61, 49, 41] (by decide)), (m.upC 57 0 [61, 49, 25] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)), ⟨(m.upC 57 1 [59, 41, 25] (by decide)), (m.upC 57 1 [61, 49, 25] (by decide))⟩⟩, ⟨(m.upC 57 1 [49, 41, 25] (by decide)), ⟨(m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)), (m.sepC 58 (by decide))⟩, ⟨(m.upC 58 0 [59, 62, 50] (by decide)), ⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 62, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [59, 50, 42] (by decide)), ⟨(m.upC 58 0 [59, 50, 26] (by decide)), (m.upC 58 0 [59, 42, 26] (by decide))⟩⟩, ⟨(m.upC 58 0 [50, 42, 26] (by decide)), ⟨(m.upC 58 1 [59, 62, 26] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 59 (by decide)), ⟨(m.upC 59 0 [58, 57, 51] (by decide)), (m.upC 59 0 [58, 57, 27] (by decide))⟩⟩, ⟨(m.upC 59 0 [57, 51, 27] (by decide)), ⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), ⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩, ⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), ⟨(m.upC 59 1 [58, 57, 51] (by decide)), (m.upC 59 1 [58, 51, 43] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 59 1 [58, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩, ⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), ⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)), (m.pinC 60 0 (by decide))⟩⟩⟩, ⟨⟨(m.pinC 60 1 (by decide)), ⟨(m.upC 60 0 [61, 62] (by decide)), (m.upC 60 0 [61, 56] (by decide))⟩⟩, ⟨(m.upC 60 0 [61, 52] (by decide)), ⟨(m.upC 60 0 [61, 44] (by decide)), (m.upC 60 0 [61, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [62, 44] (by decide)), ⟨(m.upC 60 0 [62, 28] (by decide)), (m.upC 60 0 [56, 52] (by decide))⟩⟩, ⟨(m.upC 60 0 [56, 44] (by decide)), ⟨(m.upC 60 0 [56, 28] (by decide)), (m.upC 60 0 [52, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [52, 28] (by decide)), ⟨(m.upC 60 0 [44, 28] (by decide)), (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))⟩⟩, ⟨(m.upC 60 1 [61, 62] (by decide)), ⟨(m.upC 60 1 [61, 56] (by decide)), (m.upC 60 1 [61, 52] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 60 1 [61, 28] (by decide)), ⟨(m.upC 60 1 [62, 28] (by decide)), (m.upC 60 1 [56, 44] (by decide))⟩⟩, ⟨(m.upC 60 1 [56, 28] (by decide)), ⟨(m.upC 60 1 [52, 44] (by decide)), (m.upC 60 1 [52, 28] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), ⟨(m.sepC 61 (by decide)), (m.upC 61 0 [60, 57, 53] (by decide))⟩⟩, ⟨(m.upC 61 0 [60, 53, 45] (by decide)), ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), (m.upC 61 1 [60, 57, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 1 [60, 57, 45] (by decide)), ⟨(m.upC 61 1 [60, 57, 29] (by decide)), (m.upC 61 1 [60, 53, 45] (by decide))⟩⟩, ⟨(m.upC 61 1 [60, 53, 29] (by decide)), ⟨(m.upC 61 1 [60, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 62 (by decide)), ⟨(m.upC 62 0 [63, 60, 58] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩, ⟨(m.upC 62 1 [60, 58, 54] (by decide)), ⟨(m.upC 62 1 [60, 58, 46] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.upC 62 1 [60, 46, 30] (by decide))⟩, ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), ⟨(m.upC 63 0 [62, 59, 31] (by decide)), (m.upC 63 0 [61, 59, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [62, 55, 31] (by decide)), ⟨(m.upC 63 1 [62, 47, 31] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩⟩, ⟨(m.upC 63 1 [61, 47, 31] (by decide)), ⟨(m.upC 63 1 [59, 47, 31] (by decide)), (m.upC 63 1 [55, 47, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 0 0 (by decide)), ⟨(m.conC 0 (by decide)), (m.bitC 0 0 1 (by decide))⟩⟩, ⟨(m.conC 1 (by decide)), ⟨(m.bitC 0 0 2 (by decide)), (m.conC 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 0 3 (by decide)), ⟨(m.conC 3 (by decide)), (m.bitC 0 0 4 (by decide))⟩⟩, ⟨(m.conC 4 (by decide)), ⟨(m.bitC 2 0 0 (by decide)), (m.bitC 2 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 2 0 2 (by decide)), (m.bitC 3 0 0 (by decide))⟩, ⟨(m.bitC 5 0 0 (by decide)), ⟨(m.bitC 5 0 1 (by decide)), (m.bitC 6 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 9 0 0 (by decide)), ⟨(m.bitC 9 0 1 (by decide)), (m.bitC 10 0 0 (by decide))⟩⟩, ⟨(m.bitC 11 0 0 (by decide)), ⟨(m.bitC 11 0 1 (by decide)), (m.bitC 11 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 11 0 4 (by decide)), ⟨(m.bitC 12 0 0 (by decide)), (m.bitC 12 0 1 (by decide))⟩⟩, ⟨(m.bitC 12 0 2 (by decide)), ⟨(m.bitC 12 0 4 (by decide)), (m.bitC 13 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 13 0 1 (by decide)), ⟨(m.bitC 14 0 0 (by decide)), (m.bitC 14 0 2 (by decide))⟩⟩, ⟨(m.bitC 17 0 0 (by decide)), ⟨(m.bitC 17 0 1 (by decide)), (m.bitC 17 0 4 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 18 0 1 (by decide)), (m.bitC 18 0 3 (by decide))⟩, ⟨(m.bitC 19 0 0 (by decide)), ⟨(m.bitC 19 0 1 (by decide)), (m.bitC 19 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 0 3 (by decide)), ⟨(m.bitC 19 0 4 (by decide)), (m.bitC 20 0 0 (by decide))⟩⟩, ⟨(m.bitC 20 0 2 (by decide)), ⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 22 0 0 (by decide)), ⟨(m.bitC 22 0 1 (by decide)), (m.bitC 22 0 2 (by decide))⟩⟩, ⟨(m.bitC 24 0 0 (by decide)), ⟨(m.bitC 24 0 1 (by decide)), (m.bitC 24 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 0 3 (by decide)), ⟨(m.bitC 24 0 4 (by decide)), (m.bitC 25 0 0 (by decide))⟩⟩, ⟨(m.bitC 25 0 1 (by decide)), ⟨(m.bitC 25 0 2 (by decide)), (m.bitC 25 0 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 26 0 0 (by decide)), (m.bitC 26 0 1 (by decide))⟩, ⟨(m.bitC 26 0 2 (by decide)), ⟨(m.bitC 26 0 4 (by decide)), (m.bitC 31 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 0 0 (by decide)), ⟨(m.bitC 35 0 1 (by decide)), (m.bitC 35 0 3 (by decide))⟩⟩, ⟨(m.bitC 35 0 4 (by decide)), ⟨(m.bitC 37 0 0 (by decide)), (m.bitC 37 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 37 0 2 (by decide)), ⟨(m.bitC 38 0 0 (by decide)), (m.bitC 38 0 1 (by decide))⟩⟩, ⟨(m.bitC 38 0 2 (by decide)), ⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 0 2 (by decide)), ⟨(m.bitC 40 0 3 (by decide)), (m.bitC 40 0 4 (by decide))⟩⟩, ⟨(m.bitC 41 0 0 (by decide)), ⟨(m.bitC 41 0 1 (by decide)), (m.bitC 41 0 2 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 41 0 4 (by decide)), (m.bitC 42 0 0 (by decide))⟩, ⟨(m.bitC 42 0 1 (by decide)), ⟨(m.bitC 42 0 2 (by decide)), (m.bitC 42 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 42 0 4 (by decide)), ⟨(m.bitC 45 0 0 (by decide)), (m.bitC 45 0 1 (by decide))⟩⟩, ⟨(m.bitC 48 0 0 (by decide)), ⟨(m.bitC 48 0 1 (by decide)), (m.bitC 48 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 48 0 3 (by decide)), ⟨(m.bitC 48 0 4 (by decide)), (m.bitC 49 0 0 (by decide))⟩⟩, ⟨(m.bitC 49 0 1 (by decide)), ⟨(m.bitC 50 0 0 (by decide)), (m.bitC 50 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 51 0 0 (by decide)), ⟨(m.bitC 51 0 3 (by decide)), (m.bitC 53 0 0 (by decide))⟩⟩, ⟨(m.bitC 53 0 1 (by decide)), ⟨(m.bitC 54 0 0 (by decide)), (m.bitC 57 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 59 0 0 (by decide)), (m.bitC 59 0 1 (by decide))⟩, ⟨(m.bitC 59 0 3 (by decide)), ⟨(m.bitC 59 0 4 (by decide)), (m.bitC 60 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 0 1 (by decide)), ⟨(m.bitC 60 0 2 (by decide)), (m.bitC 60 0 4 (by decide))⟩⟩, ⟨(m.bitC 61 0 0 (by decide)), ⟨(m.bitC 61 0 1 (by decide)), (m.bitC 61 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 62 0 0 (by decide)), ⟨(m.bitC 62 0 1 (by decide)), (m.bitC 0 1 0 (by decide))⟩⟩, ⟨(m.conC 6 (by decide)), ⟨(m.bitC 0 1 1 (by decide)), (m.conC 7 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 1 2 (by decide)), ⟨(m.conC 8 (by decide)), (m.bitC 0 1 3 (by decide))⟩⟩, ⟨(m.conC 9 (by decide)), ⟨(m.bitC 0 1 4 (by decide)), (m.conC 10 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.conC 11 (by decide)), (m.bitC 1 1 0 (by decide))⟩, ⟨(m.bitC 1 1 1 (by decide)), ⟨(m.bitC 3 1 0 (by decide)), (m.bitC 6 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 6 1 1 (by decide)), ⟨(m.bitC 7 1 0 (by decide)), (m.bitC 7 1 1 (by decide))⟩⟩, ⟨(m.bitC 7 1 2 (by decide)), ⟨(m.bitC 7 1 3 (by decide)), (m.bitC 7 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 9 1 0 (by decide)), ⟨(m.bitC 9 1 1 (by decide)), (m.bitC 10 1 0 (by decide))⟩⟩, ⟨(m.bitC 10 1 1 (by decide)), ⟨(m.bitC 11 1 0 (by decide)), (m.bitC 11 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 2 (by decide)), ⟨(m.bitC 11 1 3 (by decide)), (m.bitC 11 1 4 (by decide))⟩⟩, ⟨(m.bitC 12 1 0 (by decide)), ⟨(m.bitC 12 1 1 (by decide)), (m.bitC 12 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 12 1 3 (by decide)), ⟨(m.bitC 12 1 4 (by decide)), (m.bitC 13 1 0 (by decide))⟩⟩, ⟨(m.bitC 13 1 1 (by decide)), ⟨(m.bitC 17 1 0 (by decide)), (m.bitC 17 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 18 1 0 (by decide)), ⟨(m.bitC 18 1 1 (by decide)), (m.bitC 19 1 0 (by decide))⟩⟩, ⟨(m.bitC 19 1 1 (by decide)), ⟨(m.bitC 19 1 2 (by decide)), (m.bitC 19 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 19 1 5 (by decide)), ⟨(m.bitC 20 1 0 (by decide)), (m.bitC 20 1 1 (by decide))⟩⟩, ⟨(m.bitC 20 1 2 (by decide)), ⟨(m.bitC 20 1 3 (by decide)), (m.bitC 21 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 1 1 (by decide)), ⟨(m.bitC 21 1 2 (by decide)), (m.bitC 22 1 0 (by decide))⟩⟩, ⟨(m.bitC 22 1 1 (by decide)), ⟨(m.bitC 24 1 0 (by decide)), (m.bitC 24 1 2 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 24 1 3 (by decide)), (m.bitC 25 1 0 (by decide))⟩, ⟨(m.bitC 25 1 1 (by decide)), ⟨(m.bitC 26 1 0 (by decide)), (m.bitC 26 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 29 1 0 (by decide)), ⟨(m.bitC 29 1 1 (by decide)), (m.bitC 30 1 0 (by decide))⟩⟩, ⟨(m.bitC 30 1 1 (by decide)), ⟨(m.bitC 30 1 4 (by decide)), (m.bitC 31 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 31 1 1 (by decide)), ⟨(m.bitC 31 1 2 (by decide)), (m.bitC 31 1 3 (by decide))⟩⟩, ⟨(m.bitC 31 1 4 (by decide)), ⟨(m.bitC 33 1 0 (by decide)), (m.bitC 33 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 34 1 0 (by decide)), ⟨(m.bitC 34 1 1 (by decide)), (m.bitC 36 1 0 (by decide))⟩⟩, ⟨(m.bitC 36 1 2 (by decide)), ⟨(m.bitC 38 1 0 (by decide)), (m.bitC 38 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 40 1 0 (by decide)), (m.bitC 40 1 3 (by decide))⟩, ⟨(m.bitC 41 1 0 (by decide)), ⟨(m.bitC 41 1 1 (by decide)), (m.bitC 43 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 43 1 2 (by decide)), ⟨(m.bitC 43 1 3 (by decide)), (m.bitC 45 1 0 (by decide))⟩⟩, ⟨(m.bitC 45 1 1 (by decide)), ⟨(m.bitC 46 1 0 (by decide)), (m.bitC 46 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 46 1 4 (by decide)), ⟨(m.bitC 47 1 0 (by decide)), (m.bitC 47 1 1 (by decide))⟩⟩, ⟨(m.bitC 47 1 2 (by decide)), ⟨(m.bitC 47 1 3 (by decide)), (m.bitC 47 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 1 0 (by decide)), ⟨(m.bitC 48 1 1 (by decide)), (m.bitC 48 1 2 (by decide))⟩⟩, ⟨(m.bitC 48 1 3 (by decide)), ⟨(m.bitC 48 1 4 (by decide)), (m.bitC 51 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 51 1 3 (by decide)), (m.bitC 51 1 5 (by decide))⟩, ⟨(m.bitC 53 1 0 (by decide)), ⟨(m.bitC 53 1 1 (by decide)), (m.bitC 53 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 54 1 0 (by decide)), ⟨(m.bitC 54 1 1 (by decide)), (m.bitC 55 1 0 (by decide))⟩⟩, ⟨(m.bitC 55 1 1 (by decide)), ⟨(m.bitC 55 1 2 (by decide)), (m.bitC 55 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 55 1 4 (by decide)), ⟨(m.bitC 57 1 0 (by decide)), (m.bitC 57 1 1 (by decide))⟩⟩, ⟨(m.bitC 57 1 2 (by decide)), ⟨(m.bitC 58 1 0 (by decide)), (m.bitC 58 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 1 0 (by decide)), ⟨(m.bitC 59 1 4 (by decide)), (m.bitC 60 1 0 (by decide))⟩⟩, ⟨(m.bitC 60 1 1 (by decide)), ⟨(m.bitC 60 1 2 (by decide)), (m.bitC 60 1 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 60 1 4 (by decide)), (m.bitC 61 1 0 (by decide))⟩, ⟨(m.bitC 61 1 1 (by decide)), ⟨(m.bitC 62 1 0 (by decide)), (m.bitC 62 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 7 0 (by decide)), ⟨(m.pairC 4 1 7 0 (by decide)), (m.pairC 4 0 8 1 (by decide))⟩⟩, ⟨(m.pairC 4 0 11 0 (by decide)), ⟨(m.pairC 4 1 11 0 (by decide)), (m.pairC 4 0 16 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 16 1 (by decide)), ⟨(m.pairC 4 1 16 0 (by decide)), (m.pairC 4 1 16 1 (by decide))⟩⟩, ⟨(m.pairC 4 0 19 0 (by decide)), ⟨(m.pairC 4 1 19 0 (by decide)), (m.pairC 4 0 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 22 0 (by decide)), ⟨(m.pairC 4 0 25 0 (by decide)), (m.pairC 4 0 26 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 28 0 (by decide)), ⟨(m.pairC 4 0 28 1 (by decide)), (m.pairC 4 1 28 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 4 0 32 0 (by decide)), (m.pairC 4 0 32 1 (by decide))⟩, ⟨(m.pairC 4 1 32 0 (by decide)), ⟨(m.pairC 4 1 32 1 (by decide)), (m.pairC 4 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 41 0 (by decide)), ⟨(m.pairC 4 0 44 1 (by decide)), (m.pairC 4 1 44 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 47 0 (by decide)), ⟨(m.pairC 4 1 47 0 (by decide)), (m.pairC 4 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 52 1 (by decide)), ⟨(m.pairC 4 1 52 0 (by decide)), (m.pairC 4 1 52 1 (by decide))⟩⟩, ⟨(m.pairC 4 0 55 0 (by decide)), ⟨(m.pairC 4 1 55 0 (by decide)), (m.pairC 4 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 56 1 (by decide)), ⟨(m.pairC 4 1 56 0 (by decide)), (m.pairC 4 1 56 1 (by decide))⟩⟩, ⟨(m.pairC 7 0 8 0 (by decide)), ⟨(m.pairC 7 0 8 1 (by decide)), (m.pairC 7 0 11 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩, ⟨(m.pairC 7 0 19 0 (by decide)), ⟨(m.pairC 7 0 21 0 (by decide)), (m.pairC 7 0 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 25 0 (by decide)), ⟨(m.pairC 7 0 26 0 (by decide)), (m.pairC 7 0 28 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 28 1 (by decide)), ⟨(m.pairC 7 0 32 0 (by decide)), (m.pairC 7 0 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 35 0 (by decide)), ⟨(m.pairC 7 0 41 0 (by decide)), (m.pairC 7 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 44 1 (by decide)), ⟨(m.pairC 7 0 47 0 (by decide)), (m.pairC 7 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 52 1 (by decide)), ⟨(m.pairC 7 0 55 0 (by decide)), (m.pairC 7 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 56 1 (by decide)), ⟨(m.pairC 8 0 11 0 (by decide)), (m.pairC 8 1 11 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 8 0 16 0 (by decide)), (m.pairC 8 0 16 1 (by decide))⟩, ⟨(m.pairC 8 1 16 0 (by decide)), ⟨(m.pairC 8 1 16 1 (by decide)), (m.pairC 8 0 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 19 0 (by decide)), ⟨(m.pairC 8 0 21 0 (by decide)), (m.pairC 8 1 21 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 25 0 (by decide)), ⟨(m.pairC 8 1 25 0 (by decide)), (m.pairC 8 0 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 26 0 (by decide)), ⟨(m.pairC 8 0 28 0 (by decide)), (m.pairC 8 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 8 1 28 0 (by decide)), ⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 32 1 (by decide)), ⟨(m.pairC 8 1 32 0 (by decide)), (m.pairC 8 1 32 1 (by decide))⟩⟩, ⟨(m.pairC 8 0 35 0 (by decide)), ⟨(m.pairC 8 1 35 0 (by decide)), (m.pairC 8 0 41 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 41 0 (by decide)), ⟨(m.pairC 8 0 44 0 (by decide)), (m.pairC 8 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 8 1 44 0 (by decide)), ⟨(m.pairC 8 1 44 1 (by decide)), (m.pairC 8 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 47 0 (by decide)), ⟨(m.pairC 8 0 52 0 (by decide)), (m.pairC 8 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 8 1 52 0 (by decide)), ⟨(m.pairC 8 1 52 1 (by decide)), (m.pairC 8 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 55 0 (by decide)), ⟨(m.pairC 8 0 56 0 (by decide)), (m.pairC 8 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 8 1 56 0 (by decide)), ⟨(m.pairC 8 1 56 1 (by decide)), (m.pairC 11 0 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 16 1 (by decide)), ⟨(m.pairC 11 0 19 0 (by decide)), (m.pairC 11 0 21 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 22 0 (by decide)), ⟨(m.pairC 11 0 25 0 (by decide)), (m.pairC 11 0 26 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.pairC 11 0 28 0 (by decide)), (m.pairC 11 0 28 1 (by decide))⟩, ⟨(m.pairC 11 0 32 0 (by decide)), ⟨(m.pairC 11 0 32 1 (by decide)), (m.pairC 11 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 41 0 (by decide)), ⟨(m.pairC 11 0 44 0 (by decide)), (m.pairC 11 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 11 0 47 0 (by decide)), ⟨(m.pairC 11 0 52 0 (by decide)), (m.pairC 11 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 55 0 (by decide)), ⟨(m.pairC 11 0 56 0 (by decide)), (m.pairC 11 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 16 0 19 0 (by decide)), ⟨(m.pairC 16 1 19 0 (by decide)), (m.pairC 16 0 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 22 0 (by decide)), ⟨(m.pairC 16 0 25 0 (by decide)), (m.pairC 16 0 26 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 26 0 (by decide)), ⟨(m.pairC 16 0 28 0 (by decide)), (m.pairC 16 0 28 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 1 28 0 (by decide)), (m.pairC 16 1 28 1 (by decide))⟩, ⟨(m.pairC 16 0 32 1 (by decide)), ⟨(m.pairC 16 1 32 0 (by decide)), (m.pairC 16 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 35 0 (by decide)), ⟨(m.pairC 16 0 41 0 (by decide)), (m.pairC 16 1 41 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 44 0 (by decide)), ⟨(m.pairC 16 0 44 1 (by decide)), (m.pairC 16 1 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 44 1 (by decide)), ⟨(m.pairC 16 0 47 0 (by decide)), (m.pairC 16 1 47 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 52 0 (by decide)), ⟨(m.pairC 16 0 52 1 (by decide)), (m.pairC 16 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 55 0 (by decide)), ⟨(m.pairC 16 1 55 0 (by decide)), (m.pairC 16 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 56 1 (by decide)), ⟨(m.pairC 16 1 56 0 (by decide)), (m.pairC 16 1 56 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 19 0 21 0 (by decide)), (m.pairC 19 0 22 0 (by decide))⟩, ⟨(m.pairC 19 0 25 0 (by decide)), ⟨(m.pairC 19 0 26 0 (by decide)), (m.pairC 19 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 28 1 (by decide)), ⟨(m.pairC 19 0 32 0 (by decide)), (m.pairC 19 0 32 1 (by decide))⟩⟩, ⟨(m.pairC 19 0 35 0 (by decide)), ⟨(m.pairC 19 0 41 0 (by decide)), (m.pairC 19 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 44 1 (by decide)), ⟨(m.pairC 19 0 47 0 (by decide)), (m.pairC 19 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 52 1 (by decide)), ⟨(m.pairC 19 0 55 0 (by decide)), (m.pairC 19 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 56 1 (by decide)), ⟨(m.pairC 21 0 22 0 (by decide)), (m.pairC 21 0 28 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 32 0 (by decide)), ⟨(m.pairC 21 0 32 1 (by decide)), (m.pairC 21 0 35 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 21 0 44 0 (by decide)), (m.pairC 21 0 47 0 (by decide))⟩, ⟨(m.pairC 21 0 52 0 (by decide)), ⟨(m.pairC 21 0 55 0 (by decide)), (m.pairC 21 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 28 0 (by decide)), ⟨(m.pairC 22 0 35 0 (by decide)), (m.pairC 22 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 47 0 (by decide)), ⟨(m.pairC 22 0 52 0 (by decide)), (m.pairC 22 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 56 0 (by decide)), ⟨(m.pairC 25 0 26 0 (by decide)), (m.pairC 25 0 28 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 28 1 (by decide)), ⟨(m.pairC 25 0 32 0 (by decide)), (m.pairC 25 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 35 0 (by decide)), ⟨(m.pairC 25 0 41 0 (by decide)), (m.pairC 25 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 44 1 (by decide)), ⟨(m.pairC 25 0 47 0 (by decide)), (m.pairC 25 0 52 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩, ⟨(m.pairC 25 0 56 0 (by decide)), ⟨(m.pairC 25 0 56 1 (by decide)), (m.pairC 26 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 28 1 (by decide)), ⟨(m.pairC 26 0 32 0 (by decide)), (m.pairC 26 0 32 1 (by decide))⟩⟩, ⟨(m.pairC 26 0 35 0 (by decide)), ⟨(m.pairC 26 0 41 0 (by decide)), (m.pairC 26 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 26 0 47 0 (by decide)), ⟨(m.pairC 26 0 52 0 (by decide)), (m.pairC 26 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 56 0 (by decide)), ⟨(m.pairC 26 0 56 1 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 32 1 (by decide)), ⟨(m.pairC 28 1 32 0 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩⟩, ⟨(m.pairC 28 0 35 0 (by decide)), ⟨(m.pairC 28 1 35 0 (by decide)), (m.pairC 28 0 41 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 28 1 41 0 (by decide)), (m.pairC 28 0 44 1 (by decide))⟩, ⟨(m.pairC 28 1 44 0 (by decide)), ⟨(m.pairC 28 0 47 0 (by decide)), (m.pairC 28 1 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 52 0 (by decide)), ⟨(m.pairC 28 0 52 1 (by decide)), (m.pairC 28 1 52 0 (by decide))⟩⟩, ⟨(m.pairC 28 1 52 1 (by decide)), ⟨(m.pairC 28 0 55 0 (by decide)), (m.pairC 28 1 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 56 0 (by decide)), ⟨(m.pairC 28 0 56 1 (by decide)), (m.pairC 28 1 56 0 (by decide))⟩⟩, ⟨(m.pairC 28 1 56 1 (by decide)), ⟨(m.pairC 32 0 35 0 (by decide)), (m.pairC 32 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 41 0 (by decide)), ⟨(m.pairC 32 1 41 0 (by decide)), (m.pairC 32 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 44 1 (by decide)), ⟨(m.pairC 32 1 44 0 (by decide)), (m.pairC 32 1 44 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 32 0 47 0 (by decide)), (m.pairC 32 1 47 0 (by decide))⟩, ⟨(m.pairC 32 0 52 0 (by decide)), ⟨(m.pairC 32 0 52 1 (by decide)), (m.pairC 32 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 55 0 (by decide)), ⟨(m.pairC 32 1 55 0 (by decide)), (m.pairC 32 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 56 1 (by decide)), ⟨(m.pairC 32 1 56 0 (by decide)), (m.pairC 32 1 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 35 0 41 0 (by decide)), ⟨(m.pairC 35 0 44 0 (by decide)), (m.pairC 35 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 35 0 47 0 (by decide)), ⟨(m.pairC 35 0 52 0 (by decide)), (m.pairC 35 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 55 0 (by decide)), ⟨(m.pairC 35 0 56 0 (by decide)), (m.pairC 35 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 41 0 44 0 (by decide)), ⟨(m.pairC 41 0 47 0 (by decide)), (m.pairC 41 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 41 0 55 0 (by decide)), ⟨(m.pairC 41 0 56 0 (by decide)), (m.pairC 41 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 44 0 47 0 (by decide)), ⟨(m.pairC 44 1 47 0 (by decide)), (m.pairC 44 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 52 1 (by decide)), ⟨(m.pairC 44 1 52 0 (by decide)), (m.pairC 44 1 52 1 (by decide))⟩⟩, ⟨(m.pairC 44 0 55 0 (by decide)), ⟨(m.pairC 44 1 55 0 (by decide)), (m.pairC 44 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 44 0 56 1 (by decide)), ⟨(m.pairC 44 1 56 0 (by decide)), (m.pairC 47 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 47 0 52 1 (by decide)), ⟨(m.pairC 47 0 55 0 (by decide)), (m.pairC 47 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 47 0 56 1 (by decide)), ⟨(m.pairC 52 0 55 0 (by decide)), (m.pairC 52 1 55 0 (by decide))⟩⟩, ⟨(m.pairC 52 0 56 1 (by decide)), ⟨(m.pairC 52 1 56 0 (by decide)), (m.pairC 55 0 56 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 55 0 56 1 (by decide)), extraU0⟩, ⟨extraU1, ⟨extraU3, (m.upC 0 0 [2, 4] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [2, 16] (by decide)), ⟨(m.upC 0 1 [1, 32] (by decide)), (m.upC 0 1 [2, 16] (by decide))⟩⟩, ⟨(m.upC 2 0 [0, 6, 34] (by decide)), ⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)), ⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)), (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))⟩⟩, ⟨(m.upC 6 0 [2, 14, 22] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 1 [7, 22, 38] (by decide)), ⟨(m.upC 6 1 [2, 14, 38] (by decide)), (m.upC 6 1 [14, 22, 38] (by decide))⟩⟩, ⟨(m.upC 7 1 [6, 3, 23] (by decide)), ⟨(m.upC 11 1 [10, 3, 43] (by decide)), (m.upC 12 0 [14, 4] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 14 0 [12, 10, 30] (by decide)), (m.upC 14 0 [12, 6, 46] (by decide))⟩, ⟨(m.upC 15 1 [14, 31, 47] (by decide)), ⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 1 [24, 0, 48] (by decide)), ⟨(m.upC 17 1 [25, 1, 49] (by decide)), (m.upC 19 0 [18, 17, 23] (by decide))⟩⟩, ⟨(m.upC 19 0 [18, 17, 3] (by decide)), ⟨(m.upC 19 1 [18, 17, 3] (by decide)), (m.upC 19 1 [18, 3, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 0 [20, 17, 5] (by decide)), ⟨(m.upC 21 0 [20, 17, 53] (by decide)), (m.upC 21 0 [17, 29, 5] (by decide))⟩⟩, ⟨(m.upC 21 0 [17, 29, 53] (by decide)), ⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), (m.upC 22 1 [20, 18, 6] (by decide))⟩⟩⟩, ⟨⟨(m.upC 25 0 [17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.upC 26 0 [18, 10, 58] (by decide))⟩⟩, ⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)), ⟨(m.upC 26 1 [24, 30, 58] (by decide)), (m.upC 26 1 [30, 18, 58] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 1 [26, 31, 59] (by decide))⟩, ⟨(m.upC 30 0 [31, 22, 62] (by decide)), ⟨(m.upC 30 0 [31, 14, 62] (by decide)), (m.upC 31 1 [29, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 1 [33, 48, 0] (by decide)), ⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.upC 32 1 [36, 48, 0] (by decide))⟩⟩, ⟨(m.upC 32 1 [40, 48, 0] (by decide)), ⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)), ⟨(m.sepC 34 (by decide)), (m.upC 34 0 [35, 50, 2] (by decide))⟩⟩, ⟨(m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)), ⟨(m.upC 34 1 [38, 50, 2] (by decide)), (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), ⟨(m.upC 37 0 [39, 45, 5] (by decide)), (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))⟩⟩, ⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), ⟨(m.upC 41 0 [40, 45, 57] (by decide)), (m.upC 41 0 [40, 45, 9] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 41 0 [40, 33, 57] (by decide)), (m.upC 41 0 [40, 57, 9] (by decide))⟩, ⟨(m.upC 41 1 [43, 45, 33] (by decide)), ⟨(m.upC 41 1 [43, 45, 57] (by decide)), (m.upC 41 1 [43, 45, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)), ⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)), (m.upC 46 0 [42, 62, 14] (by decide))⟩⟩, ⟨(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)), ⟨(m.upC 48 0 [49, 32] (by decide)), (m.upC 48 0 [50, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [50, 16] (by decide)), ⟨(m.upC 48 1 [49, 16] (by decide)), (m.upC 48 1 [50, 56] (by decide))⟩⟩, ⟨(m.upC 48 1 [50, 16] (by decide)), ⟨(m.upC 49 0 [48, 51, 53] (by decide)), (m.upC 49 0 [48, 57, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 33, 17] (by decide)), ⟨(m.upC 49 1 [48, 57, 17] (by decide)), (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩, ⟨(m.upC 50 0 [48, 58, 34] (by decide)), ⟨(m.upC 50 1 [48, 34, 18] (by decide)), (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), (m.upC 57 0 [49, 41, 25] (by decide))⟩, ⟨(m.upC 57 1 [59, 61, 49] (by decide)), ⟨(m.upC 57 1 [59, 61, 25] (by decide)), (m.upC 57 1 [59, 49, 41] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)), ⟨(m.upC 58 0 [62, 42, 26] (by decide)), (m.upC 58 1 [59, 50, 26] (by decide))⟩⟩, ⟨(m.upC 58 1 [62, 50, 26] (by decide)), ⟨(m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)), (m.upC 59 1 [58, 57, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 59 1 [51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.upC 60 0 [62, 52] (by decide))⟩⟩, ⟨(m.upC 62 0 [63, 60, 54] (by decide)), ⟨(m.upC 62 0 [60, 58, 46] (by decide)), (m.upC 62 0 [60, 58, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 58, 30] (by decide)), ⟨(m.bitC 6 0 1 (by decide)), (m.bitC 10 0 1 (by decide))⟩⟩, ⟨(m.bitC 11 0 2 (by decide)), ⟨(m.bitC 12 0 3 (by decide)), (m.bitC 18 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 33 0 0 (by decide)), (m.bitC 33 0 1 (by decide))⟩, ⟨(m.bitC 34 0 0 (by decide)), ⟨(m.bitC 35 0 2 (by decide)), (m.bitC 36 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 36 0 2 (by decide)), ⟨(m.bitC 36 0 3 (by decide)), (m.bitC 39 0 0 (by decide))⟩⟩, ⟨(m.bitC 39 0 2 (by decide)), ⟨(m.bitC 46 0 0 (by decide)), (m.bitC 46 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 46 0 2 (by decide)), ⟨(m.bitC 57 0 1 (by decide)), (m.bitC 3 1 1 (by decide))⟩⟩, ⟨(m.bitC 3 1 2 (by decide)), ⟨(m.bitC 6 1 4 (by decide)), (m.bitC 13 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 13 1 3 (by decide)), ⟨(m.bitC 21 1 3 (by decide)), (m.bitC 25 1 2 (by decide))⟩⟩, ⟨(m.bitC 30 1 2 (by decide)), ⟨(m.bitC 36 1 3 (by decide)), (m.bitC 40 1 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 41 1 2 (by decide)), (m.bitC 43 1 1 (by decide))⟩, ⟨(m.bitC 49 1 1 (by decide)), ⟨(m.bitC 50 1 0 (by decide)), (m.bitC 51 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 51 1 2 (by decide)), ⟨(m.bitC 54 1 4 (by decide)), (m.bitC 58 1 2 (by decide))⟩⟩, ⟨(m.bitC 59 1 1 (by decide)), ⟨(m.bitC 59 1 2 (by decide)), (m.bitC 59 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 28 1 (by decide)), ⟨(m.pairC 4 0 38 0 (by decide)), (m.pairC 4 1 38 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 38 0 (by decide)), ⟨(m.pairC 8 1 22 0 (by decide)), (m.pairC 8 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 38 0 (by decide)), ⟨(m.pairC 11 0 38 0 (by decide)), (m.pairC 16 1 21 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 22 0 (by decide)), ⟨(m.pairC 16 0 38 0 (by decide)), (m.pairC 16 1 38 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 1 52 1 (by decide)), ⟨(m.pairC 19 0 38 0 (by decide)), (m.pairC 21 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 56 1 (by decide)), ⟨(m.pairC 22 0 32 1 (by decide)), (m.pairC 22 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 44 0 (by decide)), ⟨(m.pairC 25 0 38 0 (by decide)), (m.pairC 26 0 38 0 (by decide))⟩⟩, ⟨(m.pairC 28 0 38 0 (by decide)), ⟨(m.pairC 28 1 38 0 (by decide)), (m.pairC 32 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 38 0 (by decide)), ⟨(m.pairC 35 0 38 0 (by decide)), (m.pairC 38 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 38 0 44 0 (by decide)), ⟨(m.pairC 38 0 44 1 (by decide)), (m.pairC 38 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 52 0 (by decide)), ⟨(m.pairC 38 0 52 1 (by decide)), (m.pairC 38 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 38 0 56 0 (by decide)), ⟨(m.pairC 38 0 56 1 (by decide)), (m.pairC 44 1 56 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed313Bank.Shared0


namespace Packed313Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed313Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1838083a081d000e0ff683fb607ec1bed05f680fb077b706f602f6867b413d803db0f76077681bb435d815dbc05d839da0ced02760c76c11d801da1f6d07b603b6e1b6c0b6d01b6875b035b6056c196d04b6805b079b7c1cd80cda1a6d05360136871b60c6c046d0436801b07eb707d603d686eb41758075b0ed606d6816b43358135bc03583d5a0ead03560d56c1558055a1cad06560256e08ac00ad0f9683cb01cb61b2c0b2d0196874b034b7e052c192d0496804b078b41c5b03160d16828b40458385b830b010b4105a002c1fcd83f301f34379a0bcc03cde1dcc0dcd02e686730273601cc1ecd076681b306b3705660166873341998099b0466006687d341e980e9be1b4c0b4d01a6875303536054c194d04a680530793707260326869341498049b0e260626811341098009bc3f181f1a078d0dc605c6c07183b1a0d8d02c60cc6e098c018d0f4683a301a361a8c0a8d0146872303237f02460446802343e181e1a070d86c302c34061a1d0c0d0dc0a18321a090d00860f06c1c180c1a1a0d05060106f0e060606810341018001b0ffa07fa81fd437e817eb80fd077d41bea05f419f5827d007d43dea0ef406f5f0d7a057a80bd439e819eb027a0c7a823d401e83eeb83dd01dd436ea0b740375875d035d40aea19740975e01741e75073a819d069d60a7402750e3a831d011d7043a003a87ed41f680f6b0dda05da80ed43b681b6bf02da0cda826d403683d6a0eb581ad06ad4156a02b41cb5c1968096a08b5005a0f9ac1e680e6a1b35059a019af0e9a069a814d43268126b009a0f1a838d40c68346b828d008d4386a0c340435820d000d43faa0fd407d5f0dea05ea80f543ba81bab02ea0cea8275403a83dab83b501b5435aa0ad402d587350335409aa08d400d5e1f540f5503aa86d502d5603541d5506aa81550655704aa00aa879541ca80cab0d2a052a8095438a818abfc08a810aa00550fca07ca81e561b940b9501ca87650365702ca0cca8265403283d2b074a034a86a541528052bc3928192a0495044a004ac3e281e2a07150d8a058ae03141d15068a814506456091401150f0a838501857c3428142a02150e0a060a81056081400150ff283f901f970df205f280f943bc81bcb02f20cf28279403c83dcbc1dc80dca1ae505720172c39c819ca04e50c720472e00e41f6507b281d906d960b6403650eb2835901597e1964096500b28799039940ccb0d3205328099438c818cb81190219400ca1fa40fa581e906e94174a03a41da5e0da405a50cd28269006961ea40ea5035286a902a9701520e52832940948114b00520f9283c940e48364be0b2403250e9283490149619240925009287890389703120d12828940448384b061202128209400483f8bc1f880f8a1bc505e201e2c3b881b8a05c50ce204e2e01c41ec5076281b106b160ac402c50e62833101317f0462006287d141e880e8a1b4582d100d143a8a0d440545c3288128a01450f220722c0c88348a0a4501220e22f062202228211400883f0b07c203c286e141708070b8761036140b0a19840985806107a141d0a06841a85f05420142872141908090b0442004287c141e080e0b86c102c14060a1d040d05814106414120a01041e05e0e0406050d028281008161c040c0502028201000170ffc07fc81fe437f017f301fc0efc837e40bf033f3f04fc00fc87be41df00df21af982be00be439f20cf804f9c31f011f200f90fbc07bcc0ef036f20b7901bc0ebcf06bc02bc865e412f002f30f3c073c819e434f014f3809e071e418f204780879801e07ee41f7207b81bb9f05dc01dc876e41b700b730cdc04dc806e43d701d7381ae06ae4157202b81cb9832e012e4117200b81f39e0f3807390d9c82ce00ce61d380d39029c864e024e7009c0f1c838e40c703473051c011c870e418700873fe083800390fec83f601f6437b305ec01ec877641bb00bb386760276403b21ed80ed981b606b6415b202d81cd9e0cd804d9046c803607d660f5807590dac82d600d670eac06ac8156432b012b300ac0f2c839640cb034b3e0a5802590e2c83160116410b3002c0fcc83e640f30373382e600e643b320d98059986660266403321e980e99e06981a99054c80a6072660c980499044c802607c67078c038c86c64163006330e8c068c8146432301233f008c0f0c838640c3034320a19808607064183204180819c00303fd20fe903f40df4c17d007d21de906f402f4f0cf404f4807a43dd01dd303740d7482ba405d039d3833a013a431d208e800e987da03da40ed21b680b69f01b40eb4835a40ad032d304b400b4879a41cd00cd3869a029a404d21c680c69811a021a400d21fa80fa9e07a81ba905d480ea076a60da805a90cd4826a006a70f54075481aa43550155301540e54832a409501153f802a07ca41e5207281b290594c06503a520d2902940c94e092801290f14838a018a61a280a290114870a030a7810a020a400521fc80fc981f206f24179203c81dc9c1b900b9219c904e400e4c3d901d9206c90d640564f80b207324199204c808c9803207d241e9207481b49c169006921d4906a402a4c3290129201490f240724f03240d248292404903893062402248212400903f1383e201e2437120b8803898762036240b1219880989f806207a241d1206881a890544c051039120c8902440444e00881f09078481c206c260b0803090e8483420142786420242402121e080e09818206824141202081c09c18100812080900040ff8c1fe00fe21bf105f801f8f877c037c40be219f009f1807c07bc41de206f01af1c15e005e21cf106780278c31e011e200f10fb807b8f03b80db882dc406e03ae306b802b8865c412e002e3879c039c40ce21a700a71809c071c418e204700871fe00701fb107d881ec06ec4176301d80ed8836c40b603363826c006c43d620eb006b186ac02ac405621cb00cb1e04b008b1005887cc03cc607301b31059880cc074c706980298864c4126002630f180718818c434601463e02301c310618810c020c600301fd107e881f406f4705e801e8877441ba00ba30ce804e8807443da01da3c0da035a20ad101680e68c19a009a208d100680fa8e0f5007510da882d400d461d500d5102a8865402547e01501e51072881940694414a301280e288314408a010a3801407e441f2207901b9182e400e443b220d900591e1990099100c887a403a4606901a91054880a407247064802488224401203e230788038886c4416200623e1d100d11028886440244601101e1107088184068470508010887044182008230408000887f841fc00fc3c37c017c203e10ef006f0c0bc033c209e100f00f70e0ee006e10d7082b800b861ce00ce10270863802387f00700fb083d840ec036c20b6180d8075841ac205601961c12c002c21e6107300330c34c014c202610e300630f02300430801843f401f4303d00dd082e8407403b43836801684334209a001a187a803a840d421aa00aa1f01500e50832840940114300500f9083c840e40364382c800c843a420d20052186480248402421e200e21e06201a2105108088070860c2004210410800807f0707e003e086f04178007830ee006e08170433801383f00e00f6083b040d8035820ac180b007304198204c008c1c01803e820f4103a00da0c168006821d4106a002a0f0ca004a0805043c801c8303200d208290404803883831001104108200401f8183e001e0437020b800381f0ec006c0816043300130300c00f4083a040d00350382a000a0439020c8004818220002043e020f000701e1b000b0101808740034060500190104808040078070700030086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f311d8c85b8c661208130509877f413fa08e5064e8309416f93b198f91831543cc61e4d05b88582411ca0a250b704e4661362162d0b9187c8c3ffe0c551fd482234129a0d710fe6820b43d0a0d8504c687bd43c1a0b1f060a8d7c413c216eb0f75857ac2f56086b0f3582bec1b0e167b0403824ec52d20a4d0b0485b8c579216950f058794c1ba6170b17b4878f4738217550f6a8fda42bfa1eed0f5e820642f413f69921487c8a5ed3162d0f91877f413fa0c9d04de8224c3cfa096d047285cbc15ba3fc894b4c58b43e460c550f268798c10261dfd04fe8327478d132698bac85e6244d30aa90b804f1a61a360a070ef882d8416f93869852985fca50d309b10f4f87efc1ae13fa9860a8f6a25f53162d0f91828f42c7a09fc95d4c26c4144e08a706b84f6a6136217230f918315445921fcd0416826343dea1e0d1af88f2c41ae21e8506c2857dc2d3e0da3058f8e724102627810bd582bec439209e10f75857ac10d61e6b0b3d824ec3c9a160915e485a542c16090b06858294c2ea608d306298222c3e960a2b0695829cc6f9215fd04de890a611261e7d047285cbc3e0a3fc991a887d643c9d37c98b1687bb45762096c95e4c7c8c3f3a0d5d0afe8793c11261f0504724e7263bfa2ab10fce8fe8243931f23057d8361c426216e29364c26c417fe0b9f053f835c2459309b10b9187c8c71120d710513857dc2d3e0da3060a8b7c41b82270905d587eac18d6096b0bd5821ac14d60d6b051d87fec3c0e097b0b8d85e1c2bf634490f7a827d4185a0b1f06268b126109a34209a24c7a542c16090b06858294c2ea608d306298222c3e960a2b0695829cc6fc2162d0f91831543e260c930f31833342bfa09fd0ef887e743dda096d0f5e87d1411ca2bb10f9882c7c49130c4d06164e226136217230f8682a34114e0c1516844dc262f560d1a9384c30042c420d2106c04cc263e46171b0bc3895025a130c010f918b7c41b82162106908360417560c6b0bd5829ac3c0e17871ff887a546f021ef50fce89026185a1dfd0afe8c02610261f130b714ffc62c161e0b05298794c1116170b04ea85d547be309bd1c104b7c645e235f18b83835ac3bd609e094f8c222c14a60b0a90f8c26c465e22ef18f068e1043bca0b1f045f835c265e33da1061648bc6136217231a8887bd43c1a38410f1a8305479620d710afb85a7c1b460b1f17388294c2c1616950fce821742cba15fd1e608cac442e308cb1f38c794c19152e718b168314c11161f4b05158aac4656215fd0fce87bb42d2a090b068585d4c11a60d2b05398aec44f633dc104b64eec6192608e495d8c200417fe0a1d0fae8db043c9e088306028308c2e020da50fe0823a42e520b410fde87f52556309fd1958c26f43f421fd49e58c26c42e461f0d064682a347e6217550f1e8f2427e630801058585c2c14a61e5304198222c14961e0b06ea87dd42eea1e950b2085d0c15a1213184d8858b42e462e9106b885a143d0a0d850afb82c7c64a21e3d0f9e832f412da1fcf050e887442bfa1f9d0fae85a543c9e160b0f058236414a61e530fa5835cc6d820cc9050c48746100209bd0bbe829f42e5e175911a88e34414a60c5305b985e6418c217009c68c25cc2c160a190b4a87d241aba09e10f27827ac2bd23351853587e6a46a31ef9048282c143e0a08ef06d78793c2e860a8306ae82ca43f860d991d28c78ac54a30a5305b94c9461002162d0fff877f413fa1f9d04de832742d2a096d0b05835b415ba0a530f2782f4c11160a4b0fa58372c3faa36c106a182bd4113a0d410f94859825d2309b10b9183234151a090f045f8e24479231dfd04fe87e74137a20609c48c58b43c7a1f3d0baa825b416161f0b050e8294c1aa61f4b04258db0411060ab49a88c30b4131a36109c88c26c417ee0b0f06b84844613620a1f0faf835c26c23384104d887c8c3c6a23a11270835c4182a27e1100885b8c149a3fc09808c2a0c1b5d201185c3821ac12f637e18f4482b324fc31f230f89833342bfa1df10fce82824189a09e1058f827ac13ea0a6b0b4a8586c2c161eb106588294c120a0a510525823bc2e860af49270c26c42e461f23064682a34182a326104f089e8413d61f130666829ac13fa1df10b0d878f414120c4d0baa832c4117e0b0b0528827d414a60a4b0fba4c9863e4608130426877f413fa08bf0fce826f413ea206184ea8fe862d2a2fa184458de8614a6160a93d0c7c8c2dc62ba184f08d2041b0d23a196e08346a7b4309b11c50835c4144e0bf7050f87a7c4d4238410ef28d884163d26a1860087c8c2c420d211c20836043bca0c6b1a9082c7a71430c010f918229c161e1f5f0fdf884842c420d211c20836043bca0c6b045f8d48614d6084d06268a4862e3617871a104848670821de5045f8d886109a0c4d16e08888254431701046987d4a44431f23068d8361c68431df11210c33342dc538218f1e827f250431e070bd58346c7f831e890ef84bf0613620a570f6b835c2778309b10fff85b9c2fce0d709ee0c2bec5b8317ab13c04d70617ca0a151b604e7063f9a098d056a878d470813ec18fea82954106936c184d8828b479820d710bdf879fc3d593cc1851685a7c3f3e1eac9260c58b44e821f15063e85a742bf93f4184d885c343e3e0d7093a0c315410aa29410f9187f34146a167d0bb0895062dc60a4d0ef84a5063e461f4d046685b8c3be20cc50526830b416621e089920c26c410be097f06b84b10613620a85044f835c2708309b1051f8247c1ae1204184d88307c16be0d709bc0c78d4132927818b758278277030c010b1682eac15f62e8106c0828a413c2096d0ef5836741ad617070afe4ba062d820c009b40c30042c5a0c6905348360412da3c8184b5835ac2bf534818bd585baa4903093b1c40c79ac2bd609e09840c200413620bff05cf8577c14fe3b018b80835c412a60d5305994f406136217ff064f836fc1ae139018f9182ffc2ffe22010bbf87dfc19fe0a9f05df8264c172616e29100c7c8c17fe0d930bc98214c3bfe179f0b3f85bfc2dc5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xace9966c58b43eba0add04b64b3362c5a1fa10fea826f413fa15fd0f7687d744f612f4d8b168b3943e45274d8600858b4531a164905a485d24101e168f0bc78283c3c6a0c1515c682fd4749a08f71326cead42dd13a4d851683574180a16950b058242c14a617530fa585cac1a56204d9fca8fe363d26082306118350c771b0b030f564ae36120a1f0504fb823dc11a20bf506ae85d0c4dc9298d9aea877f42bfa1e3d13c0826f42f560d1b04dd82bec1b0e1df1045a890d4656a220c9c46c5b8c511b1f3d04b64c2363e4609e10af5879ac127608fb0fe6829342c12230d8b718f436112608e49686c58b43e461f051b5a87fb47702096d04f4821f43f3616e305358204c3ef61fcc9106ca9d43c6a0bf51d7a835746fea16cf0f828dad477022ff59d5a827a26feb38810f91824ec11f61fcd0526858242dc61e7d0449823943e0a1f7706a78373c189e2de5053087f5275eb080104d8828b42e4616950b058782c12160a530f2985d4c1116168b052585cac2d560d2b0fea8275416121ee50fca82bd43eea1ffd0f2187cd42cc60d8d0b8187a4c184608a50ef14a9d62c5a1f230b2f8303c127e173f061f8aad412da1f3d0ff6822f4666a16e305178350c3cfa1f2f053082f142eb236b50ba7831743e52089d0fcc82f2c1aa61f729b5ac7c142bd23ab5903287e6a556b27350f914cad610020a2d0b1687c8c2dca0c15068a8303c127e173f061f8ccd412da2735843e85b8c10263304999ac28b42e461f2306b687cf4117a1ead0b71828bc3e960ccb0f098294c1aa60aab04558598c1b1a17030f49825143bc524358b1687c8c734a1e0d0626826442fda082d04b685dec10fa086b0b7185eec17c608749aeac7e747e4a3dc10400828b44eaa32951daa87be4120a0b050b7283054162a0c0f061f87bbc10de15f50ba182a0c3f863f558f158bd5614a60c530b8049d5666ca162c9daacca543df2090505828f6543c6a0bf512aac5a542c16090b052985d4c2e560d2b04f0857ac3cd608fb0fe6826347fe21f951fca87a4c10460c230ba185c0c13dd3f95851685c8c672a16630bfe87ff43f8533958b498790c10453d95861f87bbc10de15f5054185d0c11a21fc3057a878ac6d2b0a53052549a5610020a2d05728c592652b2c9504f048a5610d6160705be4b2561802162d0f91831542dd61eeb04f5857ac2f56086b0535879ac3fd60d1b052d8336c1b0e1e9b05ad8276c100e08870b0d824ec11f61df10fe68582414120a4d0472822c42dc6089305128209413fa1fe906e8830e43dda1f0104b687af43f061f5d0f8c836e43c512de585168222c191639e585298794c2c1608cb1f72c5a545dcb085d0b2e87ab24dcb0af50b4a8de84149532e585f182fb43d793ce595b28360259cb20e504b68267410fa092305f185b8a41cb162d0f9182fb43e7a0923058985b8a56cb0ac104584cd9619ba175d04b64f5962e620c0904724d59654a2097292b2c5fb42bda1dfc94b2c2b041ba131658bff8579464ca246504478e6943c1e1de505074c9962ffe0adf0f2f877947e4a0d5e9232c5ffc594a0c1517d2878fa40cb0a6b04f5827825f4b39a50607824fc2e7e0c3f0bf2885e2474b0ac11ed2c77c41b02171b0535831aa734b1e0d041682dec2ef617ab04358346c137617bb0ef8822d413220c4d0fda4b296528a282504de85ffc578a1e3f0ef28dc927e4b1e0d1792c8c14105937258400826c42ffe08ff0f87878fc17ea2a251f6082c2410c217010b2982d4c7c4b1e530ba98592c1b161f350fba4a89619160a8b0f298354c2ca61e8b0f2587cd45e0928258b1685ffc13fa15fd0fce87bb4578a3f051d624af163e4627810bd58346c1b0e1df10b7182934660929c58f0687932638b0afb0f7d85eac14d60b7b198487f32758b17ff05bf823fc3e1e3dc10400828b42c5a17ff04b6878fc143a1f5d0f1a82f943d5a0acf0fa585b2c14a608d30b0587d4c4a8b0b951ca2c7f042e0129458b1685ffc4a0a330505bf823fc3e1e3b051742827f42bfa1eed0f1f82f9417ea2dc10516858b42ffe0afb0b23825b4143a0a9d0f5682a4c11960acb04128794c2ea61def0b258362c2e861f350bba4ba162ffe09bd0f3e832bc14c23ec1064582a2c3ca60d530b2987a2c3c961f3517828fc1617ea1e3e9782c20043eea1f510b804ec162ffe1de50f1f4cc163f9a23059c40823ea7a0b09fd0afe87bb43d79250596e087c8c2ffe0d1b057d8591c3be2160905048278413d615eb0535879ac2c36093b047d8ade416fe08ff0f87878fc3c6a0be505fa8c7e4137a08930f3e82394195e09050530877bc41b21fd498fcc28b42c5a17ff04fe857f43dda096d050e87d74153a1ead056782a4c11960c050b6282194104a0a250f29822c43bde2ed906574ade6105a0c4d0f7a8cae453720c3f0607824fc2e7e17e5113c485e610020a2d058a834544cf317011d3cc7ab454f31f53046985b2a44f30a2d0b16827f42bfa1eed04b6828743eba0a9d0f5685d3c152608cb060285b1410ca082505128794c11621eef176c87cba53731f2304de8224c3cfa08e50f978241414c230d90f774cae63bca0be50f078357c2c1e1ebf055f82d34182a23391f9cc781c2e0e17ab06b582eac3bd6333993848278246733b5912408c4e44f420a4d1c9cc8e843be129398bd58361a62730a2d0b1689e042f560d1b057d8591c3be2160905048278413d60a6b0b0d8ab6413fa15fd0f76825b4143a1f5d054e87ab43e9e0a930465830142d8a08650412828943ca608b104f7822bc5db31ff3052885d0c16521678956cc7c8c137a08930f3e82394115e09050530827bc61b33ec1106cc5d0c11a20a8b057a8354c3c953b598b1089c2417561fab063585eac10d60a6b051d829ec15d616070bc38ea625cb309b110208b10464823f411de08bf0442223911136482f645752286917cc887c45de2082c97ccce1043c6a39190b1089c2417561fab063585eac10d60a6b051d829ec3c0e0aeb0b0385e1c7532094d11644ea662c5a1f230fe6820b43c1a) (ReplayFast.packedGroup 6 0x393386008a4ce1a1a0b911851484ce2d961eac9f19c20042c160d0b05298234c18a60a730b8087f045867172904744d0ce17fe17ff06b489e4c12120b7113e988e4a5fa716eb1cb18c44a4fa7088915e94ef4e142629c495e9c7c8c18aa27810bd582bec1b0e3901103187bd43c1a38d312698bb4e1ac62fa9048382c1c5042086b0f35859ec11f61e4d0fe64934e659a307c9c69c5c8c17fe15ff05d3828dc3d1e0b9f0aef829fc15fe16ff0b5f82cfc60fa1de50fce830543c6a21230b4a835342c161e0b04858fa7414a61e530ba987a941266172b0fc5834ac4d92166305c685c0c156a167506e149e4e6be229929dc9c783418a12b9385ff85ffc4727177f0fbf89e042f560d871c808a44a53270bff0bff8ae8472023a930bbf8a44c3efd3a9385ff8f44c3d1e15df053f85bfc47421df104f0827ac2bd60a6b0f358586c11f627e305ff87bd4167e0c151a894f44e10a62fa914894d44e63c63a131c89c214c522709e11889c5bac13d63e138bd5829ac15f61f9b1c914e84e17fe0aff11d08f04a44270a130fe64f04e3be22ba11c8089e042f561feb04f0857ac3cd6093b047d8af8a4fc71eb10504830b257c70c011091825343f9a1609052689e8411ca082514b24c78e17fe35f11efe8bf747b823fa30aff82e9c146e0b9f057f82dbc3c6a3b630fce8818c17fe1e0d0b5f87fe43bca27639f4e85a5276c70bff11d08b7743be217ef05f8827e452c620629cb1ca4e4720129638b9182ffc3c1a16bf109185d0c15060d4d05a689b241266173305298234c3c560cab0be18c18e3d2616629031c9d742d613fa384298cb345bba249d0efe857f44f0217ab06c38b4325b471f230b4887ac43c1a3aa30afe8c2343e2616cd0b718331479d93aa38b1687c8c592a16cd1e76833142dc61f4d0f898828c6b5930a38f308360241471eed04fe4fc8e19a23f7c9791c274418d20cf89391c294c3c561fc29591c300418aa09e90af4877f43d7a25238be48f772724732cd04f48ee042bd1212384008300417fe17ff0aff877fc174e17a7051b858dc131e0b9f0bcf8777c14fe167f0b7f87dfc139e378305f2877942d7e33430b808290465860d770f828783413c216eb04f585eac14d60bab0b0d8360455870b910f584cb0e145a0a0505a88e3741a861ead04658f894159530c385ff8222411620d770f1a89d0e140a17c115a1cfa741729334385168594c16a61f530f2985d4c11a6164b06c585b2c3e6a1ead06a185dd24c8716eb04f58a90e2f560a6b05d582bec3f3634438600858b413d215e90534831a412da0a2906c04de0e10020a2d05ff8840c1aee0a051f818597410ba1ead0fa58332c2d960a5306a98234c18660b330fa98920c4d920b891e41c5c04590717c11a41c2d44186124838400825441b120c311041c5f042e013f038400828b47d3a0d950be085c0418a609530fa98294c1aa608d30f15822ac2d96204c9081c7c143c6a22fc9701c790c1a8626038b3187ab411560d5306654880e145a172b04558294c1aa61ecb066587ab41a7a16ec9ffec58b415d21e9d0620857b412d92bfd8b668782267fb09e904e0837427bfb09e1060085bac13d617ab053582eac1a36161b0ef8822c42d223afd86b08360255fb0c69197ec7ea43c4922fd85ff8b794557a090905b88ddf414a21ed10bf78fdf63bf217431c6e4ddf660fa1f9d0b4a8582c3c163e9d05298794c3d4a08a5049987d2c2e5616ab1364828b42e460bff0fd082d842d5e1fd505de85ef43d5a16630bc682c0c7fb9307d96e0830042c5a0bab057d827843dd609eb0435829ac2fd6161b0fcd85ac4116215e904f48783410820d810628859a41852096c955ec200417fe273d0fce8597410ba2ddd0bf7877e42e86335d057a8b1746e7b0cd10b8049cf6145a172305ff85a542c161e0b1f4e8294c3ca61ea5045287fe42d160a4b0fa585cac2d560b6f17ee8294415ea1f750f218350c3d861f350b3187ab41b1a3fdd849e8778a5fbb27810bd58346c3be21e911bae4cf7611ca23dd864982b327bbb16c106c04b77651ba0c010b16827444f0217ab05d582bec1b0209e104f5829ac3f3615e904f4828a414d2096c9a6ec5e1c720208e49c6eccd7415e928dd96e08346c54ba1df10b488dd761162275d84f08586c14d609ea99aec28b42c963d9d0f298597410ba08cb0f564a57617fe2e5d04ec82f64139d2e5d85ff87ffc2c2e0dd90bb34a97618020bab06c0831a45fe92c5d851685c8c2ca61f530f298234c2c9616cb0bba8200c3d59279d8f91857f43e260acd16e0879ea7b3b0a4b0b258294c3ca61e2b0f958fe543d2608229f4ec28b42e46160b04858294c2ea61f4b0b95834ac7f2a0ca31fc6492763e461dfd0afe87c4c159a20110f3d835ec2dc617ab06b58304c14760c3b0472825643c49251d8b988f3b2723b0a2d100e8373c2c9e1f4f0ba1823443bca0af505258e7942c95221d842e87ab2783b0d8d0b314b07610020a2d0b4a87a5412ba1fc1133c4807610020d5d10f6877943d7e09ef063782344138a1743057a8592c5eda1e5304308594c2e0121ed851685c8c749a16950bfe87ff412161fc30ba9834aa79db09e10b7587bac2f56086b068d82a6c3c121df09fb6c794c12552f6d85168292c2c961e4b06a58294c3ca60d530469878ac11960ab3060587c242cf20ba5065485f0c4cdb0c830f564e9b615aa16950b858794c3c153c6d84f0830042dd609eb0af585eac14d61e6b0ff58346c2c3608fb0ef8830b41412296506584f6b63fd21f1896d6c27846b5b1f23062a85bac3dd615eb0bd5821ac3cd60d1b0f3d8201c12761df105668798c3e260c9304fe823943e8a1ebc9856c30042ffe26951ee6833943fee0adf04ef87f7c15021e5f0f1a830545c5a1f0505a782fd47499212d85bd8dc243be12e2d8f9189e042f561feb068d8361c3be209e104f5857ac14d61e6b0b0d824ec11f61fcd0504829342c1208b10b7182394104a0dd09ee6c5ffc4e9a0b7f047f87c3c111e0cdf0f1f878d4182a0bf51d268b794599a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb850bc28297c3dce094f0f828239474cf0a3b1f09878ea64cf16a90b3c4899e1a0e335104f44b19e174a08229a33c346c2e3617ab053582e6c18d61efb17d3ccb34688537a78fe287a24684d3ba784008f7cc2c160a5306298969c6b4f0a410b804969e18020d8105d587eac12d617ab0435835ac17360aeb0afd82b84659a17a904f44b29e1b22082904588306c3c3617ab0f3582bec10b632cd0af449c9e18a620fb1593c294c3d261e2b04114f49e7d3a28fb12134d49e1266173305298234c3c560cab1f13c809c7f292e278629883ec14a61e930b818c89e3c560c229113c28ec14f60b7b1a13cc7cc11c9242784008cb1c2e0220fb1013c7a4c2e060c2297e3c83ec2e0137c7842f85f7c12fe1eff17234cf1e10020a2d04f282bbc156a17430fc58fdb43f8531c784008cb1c3f8617430477857bc41f63e9d1da34cb1e10021e2b06958294c2ea60c5304858ed1a518f08010bd9829cc14a608d306298342c768f28fb0b804ad1e3e0a343299a3c300416c209611ed24b51e16e21f7115bd87be4120a0b050f8282784610d2e479f4e8f7ca6c8f09b1051685ffc1b9e1ec7054b8793c119e1f7706a785b3c159e1e0d0fa785d3c3c6a0c150ef28e61c1ae2093305998294c1aa6160b06658fb92730f0b4d1c8e4a61e583a1ead0b058fa1e14a61f4a9743c354c6d0f0b3306b849a1e2ffe1e0d0f1f4aa1e2c5a1f23062a82b343cc61f131e824921e14e608d306854a21e7d3a23f29843c20042ffe1fff0b338359c2dce09e70bf38205c182e094705738339c2ece1e0d05f38779c3bca0a8306ae85d0c7d3a1fc3147d8fd52640f17ff0f17832bc3bde0c45046c823243d8a0b2905b485ecc3f660a530f2982dcc1ae61f9911fdcf7c41a313dfb8b1687c8c3bfa15fd063e859f4711931fb851685c8c187a0abf05f7824bc155e0a830ba182ca411b21ec51a7dc7f0c74a209989c7dcd86c3f6528fb8fe0824541b2920fb86298254c14a60d530f15822ac7f292b7b8fff8f82c3c1a090d04298e5ec13c209169cbdc30042c5a1fff062a8ff2c13c2166706b385b9c13ce1de70bf38305c3c2e0be70ef28a4ec721617ab05d5833ac19b615db0fed87cec197616bb05438361c2c8e0855135d859f4146a1ec1067087c54144a0b9d054949aee18021f230b7183314149a1fcd0fbd833ec14d60d6b0b0d834ec116208e50b4887a441b020839119d87b041469233b8600825f418fa1e25066185b0419f1293b860087c8c3ffe16cd0fa68b56c15f616fb0f7d827ec2bf617ab0435829ac3cd60d6b060d85a6c17360d5b051d8781c3bb6083b0b438796c2f0e16db04b5822c42dc61e110b48830243d223d6506c08339c10720a830ffc830d451b522db8f0a8350c113a1fc306e58e36e14a61e2a946dc58b43ffe15fd04fe87e743dda0cbd04948f56c2ece2afd0b744f56e1ad22b2a96adc58b43e461fff103588e6c2ece0d5d06028de6c2f560d870b7183314753608e50f1d829ac2c3608b1061a857f413fa1eed130d8287412d9379b860d828ec11620c091d4d8f5924737162d0f918cb343bfa15fd063e825b43e7a1fed0b71857a41b0e269b8bd582e6a75370c010b1687c8c3ffe176706ae830145fd63c1b0b718946c18fa096d0f9e877f413da161306238291c2f56086b05d58286c4035251b8b16857f413fa1eed04b6828744c36216a9b0dc794c1ae5261b8fff878443d220ce705418bdaa78370c0106c385e1c2f560a6b060d831ac403708b10b48836025fd70c010b1687c8c3ffe0c550f80895ac2f560c1b0b4d8356c3ff608b10f0887a4419ce0a83061a857f413fa1eed04b6878a4143a08e117b585b8c3d7a1f870f8c879ac12b61fe897b5c7ffc3dc60cbd0fb38311411922203059c8fe546ad73f6d0af9495ae19b615db0fed899ac42d708b1050d8b9ae10d60a9b0f04499ae2c5a1e91041c830d42bfa09fd0f76825b43d3a0a9d067c823843c49206b860087c8c3ffe1e0704838341c160e17ab0435829ac3cd60bab052d8336c2bb61fdb05438361c3d360b5b0b0d87e6c127616e30458833143c2216910f488f5941b020ce7041c82a0c3ff2282b0bb383574565708e10600858b43ffe1fe90f1285ee42d820cf905218330c3f8609ad0f15824ac3c520a530f2987c6411e615f30fb387f64188a0d389415ccb3413d23443197e4ff2e3e462ecb14658781c1a0e0b070bd5829ac3cd61e7b0b0d824ec11f608b105048f59447ba1fcc9765c7c8c15f616fb0bd5821ac18360a3b1c85825ec11620acd06498f5925197204b1aa5827847e971fff06b385b9c13ce1de70bf38305c3c2e0be713b985d9a6a971f231966857f43e260acd0f3d825ec1af617ab0435835ac18360b9b051d87eac187608b104f48d10c7aca16590f124812e3e461fff04f08359c2dce09e70ef385f9c182e1e1705f3878d4182a1de51d2685d9c659a15fd1c8585eac17561fdb1845822c42c360a6b0f1d87dec3f9a33090b048f43261171f23050487f343ef60cfb0535835ac3f360d3b04f48d10c7aca165904498789272170c1b05bd822c414121fcc9f05c5ffc3ffe09e1040b4982e4eaa1dfd17a6857f2641723a10ef88818c13c23bf3060085bac13d617ab053582eac2c360d810b4887ac277e70ac106004afce16e20889137948fce3bca3df38f1a830542d2935f38b1687c8c3bfa33330afe4c7ce3e460c5504168ef4c3f9936f38509879324de70bff0bff8cdcc2bfe1e8f05cf8577c14fe0aff0fbf8273c40c61ef50f0685afc167e2773860a877943c6a3a4c99b9c7c8c18aa3bb3042989e0440c61e0d0bd58bb4c7ce521738f35824ea7ce71e890bb0827843dd615eb0ef5821ac3cd60d6b0b3d823ec2e0e27b29c39c286c2c36086b0535859ec3ef60d0713d9ca5a43f993bb38bff85dfc5b820c010b1687c8c17560afb06c38e40413c21eeb04f5857ac3bd6086b0535879ac1ad617db0b0d821ec12761707045885ac44a661dfd0afe879842d120d8104728364466670c130b7182b1410fa08bd04b6494ce4eaa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e0306d68258c19fe0917069089c24175617ab059d82eec14f60b7b040a830b418ea1e4c9a7fc3004198228fe9c7fcdc2416f528ff8bff8d57c1a42270905d587eac18d617ab0435829ac2d360d5b05bd87fec3c0e097b0b8d85e1c5f523a7f05678253c4cff3fc104164e9fe3e4617ff12df85f1c1b2e16f70bd7836bc14de096f0bb7821bc3cde0baf04d783574105a1df10666878d42dc60bf50f7189b7a4b7f17ff191f82dfc194e0dd70f878327c153e0dbf0ef7878fc3be20d5d0484826c42ffe1fa119a3832bc3eb20b290f62823a42f660a530499859cc16e60d7104cc877a410320ba119034e4fe3c6a0bf511ef4c4fe2c5a0cbd0b09827f43bfa09ed064e825b2547f1e5306994c8fe5fbe082c911fc305456853c3f8400826c43bc21fe105388235c13ea2f67054187ad25fbf1f231fe087e1415e20b630bb18bd7a47bf0801136f87a4c3e060c230f15834ac14a6175306298242c6dbf33f70b8049b7e145a172312078250c168616630b95822ac14a60d530b058332c41bf17951fafc2f943d592f5f8b1683154159a0c350afe827f446bf1eed0f5e878a43e31355f8600858b43e4617ff0fff8599c1ace16e70f738279c2fce0817060b8285c3c2e09470bb382b9c19ce1de706ae8887c2f560bab068d8296c15f60d870b23836043be2178104848d87c105a177b047d87e8410d61e6b05ad82c1c513e261f0b71879f4152615fd04fe82a743dda096c944fc7ffc3fd208e70f8c87d6416521ec50fb3823a4188a08c90bd987ecc14a61e53049982dcc1ae63bc10fcc82e8447f5361f91108987e3dc6174305fa878d4481d221f85bd820b4129a174305fa8cd744ede091516eb4807e2ffe1fff1fd782a14184e0c570efb8587c113e0a9f04cf8317c3dce094f05d7833bc6ade2aef1777c35741a3d36ef8fd5821ac12f60acc9577ce3bc1a3d32ef85f6827b43bf93cef8b16822f43bfa1ded044c4e3be2e860bf519ae8b03c66de276f04a68bc924edf0af51d3782344741d336f8400824542e013d6f8541877947dad356f8f7a878341a3e171f06ae885be3bca34569f37c2dec2f560d1b1e07877c274df3d9d0bba87cd42d16098b05298354c3c5608ab0fe187c0c7f29206f9f4e8965a7f5f1fff13578599c1ace16e704f385f9c182e1e1704a385d9c15ce1de714d7c3574435d31af8544877c2435f174305fa8fa74581e25969357c3004719e398e9557c78d417ea08011b9782f94515e17011f4e8cfda515f0a2d0fa98b03c11a60b4310994dcbe10020a2d0b918873c2e020c5304a987d4c581e0a5306a98234c12860b430f65822ac2d9616630f5687c0c1592093d0b764f0be10020a2d0b918582c3d9633f70b4a85c04142a09530fa98b03c1aa608d304a1822ac2d9616630f5687c0c2bc60ac90b764c73e11121df090e7c585443d93ecf85298334a5d9f172306298254c581e0a5306a98250c3c5608ab1a67c809c2cc524cf852987b2a719f08890ef882c6c10d6081b14b24bd3e5bca1fd49ba7c28b42e4617dd041e82afc3bca1e350baa8a7c42fa9254f8400826c43bc217e10ff08235c3d2e1de5040682a0c188a16b5069c8312c11a60bf29a27c28b42e4617fd0ffe8300c165e1ebf062282324101a09391ab587f0a671f08010516822a4195226789ac7c7b4c14a60c529cc7cfc3c3dea220f0bff8e4e44f0217ab05d5857d4491e0cbe9947cbe843fa9228f8b16857f43bfa0a7d14464923e18021e6106c082e444eba0cb09f87c5ffc5dee08c70afb8243c3e1e0c8f0fbb85bdc4a1e0d5d06074943e4f0217ab068d877c412123c0f0f068303c2c1e3a0f85418779463cd320f842685b8a441f39391e07c7a245e492c0f86298ac9c401d240f84008f7dc67ee17011007c5c8c18a6095305298354c3c5608ab10fb4cfde3f8223f78b0a82e527bef17230b058242c14a617530b95834ac43ef16631f7bc5a4c10452ef78bff8c6dc16fe08ff06538375c193e0cdf06df82b3c3bde1743143b8f6744e4e3d771c9c4bdde14d61efa9bbbc57f44eef1dfd1dbbc32f4117a33778b71821f412d93d77840085ffc16c20caf059487b142e020cd1058a859e419ea17f30ff98294c3ca61e2b0f4587cac3f861f350b818fe5250ef0801051685ffc3cba0c5d0f568232c2d961e53046987fcc3ea6393905b0832bc16521ec519eb4c6de4dae27810bd582eac1a361df110cb82424596e16cf06ae824fa596f09b105168f8dc1aba165d042e8293c1b9e1ec7054b8793c119e0d4f0fa787ab43bca1f4b06658294c1aa6178b05998fd9c1ae13e378400828b43dde0b270bab8597c2e7e174f05b085d0c3cba0c5d0f9787ab416521ec5046585b2c3ca608d30ff987d4c67af373d0b3c48f5e2f560b7a9eebc794c3fe52dd78400826c47b3a27270b8082f843fc208f49f6bccb1c3f852ed78499835c26daf37570b9149b5e2e4627810bd582eac1a361df104848865c632e3f970ef287e8416c2265716ab8dd5e104e0857060f87a8c3c9e0daf05418c71a5aaf39570541829bc40ad39578b918cb9c50ae0ad705af85a8c638e08ce932bc28b4115a16a70beb85b3c17de096f1a2bccb1c2e860a830fe14a15e40ae0a8318f34815e2f5e2e469fcbc7d3c2e4e08d7058f822fc12be0abf04f78fa742e86272712cbc20043c6a0c1512a24c65e592e0c3e90cbc30043c1a1e890416879843ef60d81053582e442c360cb0964bc346c3be20909144b4e25e17420d70944bc2d8410de0b27051f8247c127e0a830400828b45c4e352717b38c79c15ca17e50bab85d3c100209b1051685c8c1ae2170105c685c44148a1eb504018af9c14a609f30f15834e4404e1fc31fca85d0c11561fd906a982bca57cf0a2d0fa58372c3d5a0d43055485c54113a0bbd0f974c79e100209b11a938bd9c7ece0d710ef087f84136932e78400826c43d421ec70fe382f1c2e861ec50fac82ca469f53f6785c68b59a5ecf178b0fc58294c3ca6172b04958f89a46cf169318314f59e6b4e0d8096b3c2a0c2e220db492b3c7c8c3ffe) (ReplayFast.packedGroup 6 0x17ff0532824143bde3ced04c898804197d7f318b758326c2d360d5b051d82cec17761ffb0f038311c13c209b10b9187c8c2ffe0dc10f90834844e120acf0f1f9350418d6166b04b5829ac3cd60d6b0f2d85e1c1b7615fb3ce89d34411ca43d10b6285b8c3dc6313f0f178311411b208c9067485ecc3f66087306398294c3ca60d530ba9824cc11e617f30fa585cac2be60a0b06958f4042cc616930bd283424d7a21fd90f1c824e43c220d030541829d4197d6bd185168250c2cf20bc30654899b287a3162d0f91831543cc608930512857f413fa1fe911af5e7462e461f230bff82114198a1f450b71878bc3c2608d90464833a42f661fb306398294c3ca617530b9587f4c2be60d2b0b3187a4c3e060c23059c82034112174d18bff82994120a0c850698877bc1aba1e090bff98804197e164d045a9cd02bea30d530f555bd46145a172338a89ee443fba083704cf821fcc3c276110f9089c24127e0bab063585eac14d60b7b0b8d820b4185a094d388882634189a1fa11ba75c5463e461f9d2928857c4170a17850b2b8367c3ee261e12d2887c845dde094ead28c959c1ad245c13928c2414403d52518f9192e843e464f9130f09d8443e42270905d5831ac2f560a6b05bd8781c2e36082d06168bea42bfa71110f8982dc466114f91b0b0828e482420d5d0fab51e469f821f22bdc8c30049422429104088304414221ef104f8830dc19020cf10fcb8241415620c1b0b0d85eac14d60ceb0aed8361c3c761f7b0683820b4185a7a910f91823e411ca1713050985b8af5231f23064985f142dc616e1040998a46186a09fca148c7c8cc3c25e113c4882e142f0a0cef048298702892309d106c05e246ec221f210b1089c2417561fab063585eac10d60a6b064d828ec14f60b7b0f0382bac11761ebb0b8d82aec2f0e082d06168bea44982711105b88313466123b19048282bbc3dee1eef0af797a0413dd71118ef896d8413120a65048290802bc231f230b469e8041859761195a396844f4024ea104829ed82b4235b613508c24147f5d4a118400828b42f7277e1057285b943dca0d570b0f85d7cc3c241a106e089c242cbe0bab0bd582dec3c0e082d061682534131a1e351ff88de02efc36fa130b0987842dee166f0537835bc175e41a10f9089c2410de0bab063585eac14d60b7b0b8d85e1c105a0c2d2f908313418de080d0ef28815ac3c31f23062a82c14f402082d061687a34a9c21f7105b193e841476163b0f1d85eac10d60a6b05d5859ec2c3627090f2685e443d6154e18f9196d84f4020b450416830b4149a7b61138482eac18d617ab0535828ec3c0e178704728bea4192616e2bdb0c9d744fc55b61bd20820b4185a4361138498d86474267a0a1b0c7c8c17560c6b0bd5829ac14761e070b8d85e1c5f521df10666826242dc60a1304725858618021f2304088304414221ef104f8830dc19e20b97058282ac418360a1b0b0d85eac10d60a6b0f3d8361c13b608070f1d87dec1a0e082d0616901842dc60c930fa6823941a8a2a86a030c7c8c142617e306dc5be8614727ba0a7d0c7c8c170a1785047259e86568e2bf30ef85ee863e460ac33ad092e862d1a1e8d04eb830b416f617ab05d589c245e494da1856083602eb430801051693c843c920949044b877dc121e0a8f06c79da8483432b4727509e904a482082ca750c2dc478d976a18b91837043e4227090fbb8303c17560c6b0fb485eac14d617b3063982dec2e361787052985d4c105a0c2d0b95834acbe420b7106268cc242c1e1e1304068d33abe431f231624909029e434021209096c841b3e094f3d90c7c844acd5b21a69082dc4f4020c2d06268f1b43e4208cf0fa797a042e9d4d218f919e904105a0c2d309087c844e1242410f67831ac109a65c0b090cad1ca48141218600820443de20c37064085dc419e216970f8287c846be21eb1060d8286c2c361e1b0bd5821ac14d61e6b067582bec1b0e17db0f1d8216c659a35f31efd8239413d20a590b70500861ad260413ce087d5c97814fc1860d8586c2f560a6b06c387dec1a0e2409041652f063e460d1f3d20820b4185a0d3f3b2082134a482270906359970614d62920a2e0c920411c979c18f9197b04170a17850b2b90804c38308e5051d9a80412755ec18f919f904d9827a410416830b4109a5241138482eac18d617ab05358781c2e36178717d48d082d9830c010b16857841022161105a387b5c1a6e088132a0821348e82082d0bbd823ec10d61e6b0b9d85eec110e0b072ea051d06129a7b419c9f87f0417ea174316eb5cd062c5a0b3b05dd8781c3e0e5d41a6a09b506b1020c74a6a0c58b418aa2565040a595062c5a0c55061685dec10d6173b0bdd821d43f6a081d040a5f906ec8215e105a39880419ad7641b3209e90410596641b920830b4f4830b7b0bd582eac4e123e6eb920d0904a483393905448e63a84831f23062a837042c42270905d5831ac2f560a6b053d85c6c3c9a1df105098262451fd6041851685c8c16e217710fb882fc4f402082d061682534131a1609062698c049d02270905d585eac3c0e0bf51e1f9e604c3021ffd0fd38f5bc3d7d798184d8821c4117e1de50f1a8305479616181a7409ba042e4e5e8184068a21add030dc11c9f53a063ffe3c6d0b338279c2fce1e1704a39f204129a0bf50ba18f674182a276ebe40c7ffc105a177b043582a6cc4020be70626826443c11588199778210ad10316632440c5a4c184570818400826c4c6021ef50f0682c9c2eae0a3f061f85d0c5c4e3527054187f0c1ae21e2b04e282344fa0163018fff9d4043bcd7d01852985fcc2cf208a90b805d406f4020b270bab85cfc147e082d061682534189a66010400826c4187e2ecf1a93835c47b2a0b150b80598062bea0c3ea300c794c3e557a0185bd823ecd40317ab0f3582eac2bd63338b100c203442dd420185ff8807c1b821f31069889ffc2bfe0ba7051b87a3c173e15df053f82bfc139e17ef05b782cfc1aba393e9bffc78d447bd27ff8b1687c8c2ffe1fff062a8d3fc1406)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd9aba4cc29ac2f921f9b230c827a2f13317190be487bf48c322266b84cc30042c5a52192b0c965c42bd209e93e8c85eac19d60afb0b239186412da1f01043e85e7410d20a930f4485b82fa330c010b16831542d360bdb051d87fec3c0e0929047287af43e020ac50f7e82dc43cfa087d0b70825b49c330aeb043585beaac33162d062a92fa28c330c010b1682eac15f60d810b34825b2a433162d062a82e6c2f361f9b0bd5821ac14d60afb04038341cdbd1781986a282f24e03208e4a40ccc28c18017019851d878ec2f560a6b05d587e6cb2e215e8a7f4c5e3417421de30b81832441392080904d28346297d30bab04b585eac1ad61ffb0f03857ecdbd31ebd04b6821f43df955e9868c824642eb20be8bcf4c350c3d5959e9846c8332419d149e984d8824f42d063a6d06da85fc43e215ee99ca282002ddd32987051653ba6136208213d74835c43ca27970bd74c200417120c312574c35442e0172e98f9a833d2a5d30c5304a987d4c14a60d530469878ac115616cb3bb4593a63d6216b104c882e44c2d21df0a474c5ffcdcd21e6ea874c582c12160a530ba987d2c2e560d2b3bb4d6da42cc55769846c833a411d20cc919c756da6145a1e9304118308c16863b8cb1b4d8784ec214369853585c6afad31f230b128324c3be238ff0416555a611560d5304a9515a62eb61e3b054c945a411c949698f7e879f43fd15169851287fa2c2d316d106c0505a63eb20b290474579a616861eacb734c5ffccc92167704249e1a42c6a1e3f29348fa74b8914a698f4987c0c1845526985168314c3ea60a5304698582c2d9674698bca82e5417ca0a150f565e1a6da92722905b882fc4ef52390106c385e1cff5317ab0535831ac4e122780bbd4dc5c482925f291f9c858b43e4617ff0afe827f43c7a1eed0f1f825b4143a62c90f1787d14197a56a91384834843e620bab063585eac14d6169b06ad828ec3ff61e5b0bc39d52411c956a98600827842dd61eeb0bd5821ac17560a5b0f4d82d6cb95250a906c0572a6100216910b808f3b418a6098d052982aac41f616450f4987c0c3bc550a9860087c0412c21e291ed657ca6aa5235f10b1687c8c2ffe09e10b7587bac2f56086b06c382d6c9ee21e2f13bb9f4a62c5a0c9d0bbe825b43bda6f70aa94c7c8c2ffe27090f9882cc417560c6b0f1f85eac14d60c9b051d87eec3c0e1e870bc38982cf3a208e5044985b8c3c124a298b2683432e45308010bff9eb24b29227090b108348417561fab0635859ac12d61e3f0bd5821ac14d61e6b06b58356c17b61e0706cd8776c2c0e171b0f2d85e1c2db615fb0ef88e404107243c90f179cdc4889143c98b168cd1c2ec21fe932e49c724193a1e68b2e4c58b43e4635f30efe8f3bc197a3376b8e4c58b43e4617ff064e825b416fa37ff1e7782c4c11261def053287de2f5937cc92ca456b261aca390133d08211c1ad6089ab164c2364119244f0be64c58b42ffe270905d587eac18d6166b04b5878fc2f56086b0535879ac1ad61e070eed85c6c2f0e16db0afd877c4720208390afe827f43dda096d0f4e82a74111216890b7c8dffc3bdd5d498fac8f8cada9317ff2aa4878faea9343d10b71555267d3a64f0b2a4c361c720235f10afe565265b826949868d8361ccf4239013508585263eb22c32a0a4c2bec2bf617ab06b585bac12d63338ab24c590c2cc56649a9049412412220b890518830cc2c660a530ba98314c12165448ae24c20042ffe16351b6f878faa89308012c2485c02889308d90464833a2b09317ff0f1f858543c6a0b94a824c28b42ffe4af12bf89abc43c5e5e0932849522497121ead37f899a248c120caea5c4c20042e460ac9067487da4134a0b250652822a4168217410618830cc14660a530f29824cc196608f30b95857cc7a021f090fec824e43d06174d0b3159a262c5a17ff050e9bfc41552096d065787da4117a1f492e848356c3c0e09fd0b3285a62a91308010516858b4c6121ead050e85c0412a60d5305998f40412121df1068d85c6c113617ab0535835ac3c0e1efb0423825b4720208bd04fe58c2615920ce906d293422ba1317ab068d9a8229a13080106418fd5418456509851685ffcec121ead05649502419d21efb0fac829acb4120caeaf04c26c419965c093e045d8262ffe4a093a04878fa8c131efb0535968262e366a0985b0877c2941317ff2804878faa4130bf12df8588261b12095106185f026efe20800ae04d67c41aa60d891b435d0263c6a4df0aa04c58b42ffe0d6d0564825b419d20a7d0fac832baa013080117aa8582c3c6a5ff1850a82e52dfe31f590f94823a2efe32a210b6555fc6100217ff0b1a94fc43c7d5bf1840085ffc3c7e1e3529f8d37c4bde21701050a8314c6f420b94a6f8ccfdc2c165cf10485597c62dda092b0f298272ab3e31f4b06658294c1aa60c330599830c42ca23d00af78c2004145a1701062987d4c14a608d30b0585b2c41bd6af1a9b88200295e308d9046493dc419d217b30639973c614a617530499858cccae154f1853087e62c9e31e3519fb513c619d20a2d0bd987ecc14a61e530fa58272c3d5a0c8305f285bb2dee31f450b4c53dc611b208c935b855dc641060800b3b8c7c8c451e7b718f3e85b8ab6e30d8905185adc610020ce939b8cbd542f6553718bd9831cc14a617530629824cc2c665570bab8c22d418e955718b80995c67a0245718b289e5c61b120c30acb8c30043c420b2106c05c5c617a26670a8b8c2eac18d6096b0bd5829ac1ad61e870bc3857ec4c1566718600858b42ffe0ac3215882634141216091f9c92ec4568e09e1056785bac3dd609eb0bd5821ac14d61feb04dd85cec2f7608870b0d878fc3d620cb10482877bcc4020cbf0b26837443e024d41045a9b50297631f230bff837043e420d21138482b3c3c7e0bab0635859ac2f560a6b0f358326c2d360d5b051d87fec3cb6178706dd9d34411ca43d10b7185934197e1de5040682a0c7d3a2f671eb7836543cea0ab4a158c5ffcfe6217ab05d589c24568e0acf0bff878fc6416) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaff0fbf9cc9417e20b3f263287bd4a4cb0bff0506820341aee62450b5f5b1963d221eb0a632c5c8c17fe0ac30f6e82874d34a1ea50ffc877e4140a0b6f0bf7835dc17921e9105a289e4c1a5e08b10f58858d4179a1e0d047285afc182a09790ef285a541b72090b068187e0c2ea622030f71834ac2cc61e4306e15a69618020bff3152835dc4f260d353a6287ac42d620841060487a4412527cc5056082a6418d648a505358216469b962a5be52858d413c17ca5b7929c292b94b0c230f4995292994b20270441952962e4622033440512963c5678a585299629618a66684b452c21ac170d48a5be6c83002e14b0a2d1f4e8f7cccd0a0be51d3c57c9610720cf8b792c58542f820b950b058242c14a617530499858cc8ae226c8b992c30042c5a1f2305ff877c41636171b0f8d8226c10d60a6b0f35835ac15d608db0eed820ec18d60adb0f7d8256c108e096d1c8083274153a0b3f05fa93b141aee0a0533e2836042f9217e904f0858d41a6a16e106ac828942f8a16e30bf787b8cc04a16152412d1a14950a09431efb58096100217230b8095a1412a64fc584a18354caf8b08ab0b3159f1618021f2305ff829043e0233470560967148b8a1fa528e28209419f216e3045c8584c109a64c4a2e2c2ffc15f271c4ace2c2ffc10720cf938e2dca142fdd51c58b9182ffc3c4a17ef0f0994ba4cd094ec5860082ffcf98a74c50ffc877e416de17ef04148360415822f232162c7ce411617cc5860087ac42d62084126d05d31617fe1e0d3262ca21c2d7d44c58f9185ffc2dba32cd0b7d87bec2bf6086b0535835ac15d6081b046d8776c1076171b0f2d85e1c12d6390127d09b5143be2168d0f4682efc2e6a1fccb6a2c23c4f28a1f45054c8239410b21fe8bca2c5ffc2fd209e10b1a82cd42e6a08fd05bf823fc194e0dd70f878327c19be0dbf0f1f909143dea0a0d0406859dc197e624584c887ac2848b0c010f9185ffcaf0a16772822824a43e0208410b70957e43f4a0a253fc285b8aa08b0c01041487a4479c97f858600824a410821e09251487ac2af0b17ff050298e142dc20d590be2877bc182a2743394258e16180217ff052087c0415820961049482d1411ca698504129ca143bdd69858f9185ffc2dc61e252b428290c19f21f390f0485934510e0cbeab42cb03ccd0b1701040051a16172a16952bb882f94515d4a85a87485c8ae50b08010ba18b03c2e01428584c883432f90b1ed1165357216100217ff047e8cb3415f616fb0f7d857ec2f56086b0535835ac14761e470b8d825ac11ca597105a2877c490321e89044482a4c594e0a430b3b82814d8715305851c927e419fa08fd196682b7415f616fb0f7d857ec2f56086b0535835ac3ff2176b060d85a6c17360d5b05ed828ec15d6081b046d85c6c3cb6096b0472965c4e80a1f450ef89881618021e6105b0836043fd217c9064c5d016180217ff0f1782b142fd20b710604957e42cee6ff905749001612520d590f8085b82dff30c010bff85ba42d8216e106c085ea418821def0af296f64e17250390641834f42d9257710b768933c18a555f98600822c4158216e106ac85ea41ba149f98ffc947e2e3f30a291eee547e6180217ff0561971e42cee1f213cbc9c264f9f208e5051d878ece03217ab0535828a417561f9b3aac83602f9f30c010b16943e42bd209e90ff6828a491f217ab05ed8781c95b148f9860082eac7bb950f98600858b41736179b0fcd8216c2f56086b0535879ac17560ceb0fb585f6c1a0e1e1b056282dc4181208b10560836042dc20a290f3e831042fda1efcbcbcdd4e418025839047287d14d4f20b9b042d85eac3cd60bab068d8786c18f61df10444822c4526616b0b53cc30042c5a15e904f4950e42f923681294c571e62c5a17ff3cdc83704b2e20b21293482eac12d617ab06b582e6c17b60a3b0f03857ec11ca63b939dc825b410fa1efd0b8c87ba46d021def2dec940e2e7731fc9045e9da62c773080105169c264158a0d6d05f89d6643d5a1701050a89d0af37317ff329c835b4ea7270b90ef793ae4957208e5051d8a90c3c754eb98f3e85ea413d20b9b0bd58296c3eb617e906ac52ae6180217ff0657902e42bd209e90514831a41b020bab0fd585eac10d60bdb057582b1416e216e0b85cd6f64515e5771281c502e6180217ff05cd85e6c2f56086b06758336c2bb617db041c82b1416e20bf10b7085b04158217790ef78a2bcaee25dd8ba9cc7f24117a7998b29cc30042c5a70992c1c823943e8a4639043e825b415f615fb0bd5835ac1736096b0af48948c13d146398400950e42bd20b9b0bd58346c2c8e1df10f4482a4c14866c39960785c04e8730c1513a1550e6f13217190bd58781c3df95839851d878ece03217ab3a4c540e6100209b129349eba42e02161506a882e541862160b06c48294c5dad5bd98b91830cc3c660a53046987d2c2e560b2b3bb45776610020a2d2f0487ab42e020a1505de87aa416860b95044e8582ca3b30a5306e5587661802162d3a6c85eac17360bdb051d8781c2bd209e90472828a43fda4ad9856287bf416e21e7d0b609f3661b0216e10fd5821ac15d574d98600858b417560ceb066d8576c10725559051487fb41b027d590f7e9dd6411ca6d590f1d5dd6686b2179b042d821ac3cd617db0f0d82b1416e20bf1060495e6286b3755906005f56618020d0736acc29ac3f3675598b60827a2aab30c010516858b42ffe70190af4823942f361f9b042d821ac14d61e6b0fb585f6c1a0e1e1b056282dc417e20c090fd095e643dfa17ed0620836042d820961056085de4195e08b10ef785d642cee09f90f629d6643d5a1e1d068e858743f321f7306a98202c2ea21678abccc3004145a1f230bff879f4162616e10b6082b0415f208b10ef7859dc13f2221d3accc5b2cbc1208d30fa995dc2f33315e905cd85e6c3f3617ab0435829ac14b60b5b06839ca62dd331e7d0ff483262ed33597105d5831ac2f560a6b06ad8781c3cb67299a4b483262a5331e7d043e85b0412da09690b7d9326610d6) (ReplayFast.packedGroup 6 0xa3b0efd82bac103608db0b8d8796c2f0e096b0b748e4041a521e9d27d093734177e17350b3f5b736d01a0c00a6e6c5ffc15861edd0b9a82cd411fa0cfd05bf85dfc11fe0dd70f878327c19be0dbf22a682424c19a0a150bff87e842d12620505b0823943c5e0caf042285d64177a4ccd3a0683462999b09b105d0835c412660d3305298794c2c160c8b0b4a8795417a960cd8400826c4145a17ff0b449881416c208e50f17832bc108a17592aa68346417420d71049982ccc14a60d530b058254c1996618caaa6c20048b1a0a2ca2a6c77c4f29b0c010f9185ffcdee216c10b7085ea414b21def0472877e4168a0cc50f3785b8c3c267404bd26c58b417fe6bd52b9a834d42e6a0ac30aff828dc3d1e0b9f0bcf8577c14fe0aff0b7f825b4143a0c9d054e87a742dd20b9b0bcd87e6c18b617ab0435829ac16d60bab06758346c14b61f5b06c38591c15360b5b04038221c148e1e3b0fbd85fec7202568cb2c6cbd5412e5458d84b9835cc14a61e53062987d2c3c16618d8b8087ab42c2a0be50b4a5ba3616c24e8d8ef896a341801568d86009c2343be2470d2d46c25841b02428d0fa28239410b21f18a146c7c8c18aa17e90b5e835643f4a0a250b718cc242c261e090fc8821441885708d8f9182ffc2d121e89047282a4c2dc61745050982dbc87ca17cca386c5b84148208010fff85c0418a65269052987b4cf86a0c20ae86dd43457256d0dabb888fdccd09750d85ff904342dfe450d84298d7c45f51590d85ff859fcd7aa0853057d88f5c8819410d8b1689e042f560afb04b687a744c99560d84b98a9441731460dabb882e52f41b0a152d06c372c1a86089ca506c7a5c196e0a05392a58836a01a480d069f970367b820bff196682cfae81b0d4304b9947641139440d8f9185a343d1a1fccb406c5b042dc1480d85ff85cd4167d500d8bff878fac01b162d0f9187d2415d254b5051e9cbd419fa67f59ee08cb328feb16630bde87e62b7eb0db30bb9836a43f3173f5850a82ef4651e1694a1fac26c42e461f0d054682b5c19aa78a50585597d6136217230b428361410ae1fcf048c9e29412e561f58400828b415ca16e50f7285a545f420dd4ab7ac7e642cc646010bb95ebd6145a1ead3dea8220ccbe172f585ff85ffc2bfe0ba7051b87a3c173e179f0aef829fc2cfe0aff0fbf90ad4167e52b53f5a878d41802162d0f9182ffc18aa0ac3293a85eac18360a3b05bd877ec3ff61edd055e85af4143a0a9d0f318304c102617c905e48239416de16890ffc999d43be23347058d85c6c914a086b053582b043bb6083b056d97c943c49667585ff82fc4d5aa0d773a629f3146dde17cca93ac58b43e460bff062a82eac1a360cdb0aed879ec15f60d870b23825b4143a0c9d054e976d416de08390ffc99554936a0b7106bb93b14e98a0a1b0b0d821ac14d608070fbd82af43cc608133edac2b342f995db585ff83154179216bd0403821ac14364ec506bb82814abc949b585ff82dbc1072655505f89ab52fd6b0c01062a834d41ac227810bd582eac1b0209e10be487bac2d7a086b040354ad617fe0bf5059f50ad618aa39010bc98361c157a17ab0ffd552d6e8aa17ab05d5833ac1a360a5b0fad8336c2bb61fdb057d8361c2c8e390135ea96cd4ae6b0bff0bff85dfc659a1f7ead9ac30042c5a0bff29ea820a41b020a410f3093f542bfe0ba7051b87a3c173e179f0aef829fc15fe16ff0ef8825b4168a0a1d046e82a74167e52350f7a82834101a526506bb85afc14361e9106268b9aaa46b0bff2e1a835dcf86b0a053852570d69d8a1e91050d8586c10d60a6b054d8276c110e1e3b0f048239466120c4d0526820943f060c3906dc53f562c5a1f23196685cd42c7a4c54bdeac28b4994a1eacb5eac2ffc18fe32cd0b3f54f562c5a0bff292a8cb3412da15ff05d3828dc3d1e0b9f0bcf8577c14fe167f057f82dbc143a0c9d054e820e4167e1ff905fa9955416e20bf105ff963541aee6ad5851685c8c3c6a6f2522529f0243d5a0c83061185a4c3d26166304558354c12a66684ac6ac300468660d3527628286c2c36086b053582a6c3d361e3b36aa87e94e6aa0d8104948bc8c12c245690f125cd5618021f01042085b843c125d5585128cc22daab0c01047287d142fd24004b2aac28b42e461f2305ff877c4111216890f4485de4152617ef0b71830547d3a17430f718f7cc7b3a276f05f2835344c054a5586a9822aae4ab1e352af2549562c5a1f2305ff858f42dfe1735262acd7c413f9745585ff85ffc2dd60c1b064d85a6c1ab61edb05ed828ec3f760b7b0efd8781c3e0e0c472dca85bfc2efe08530b9a8bea2b72b0bff0bff9a59415e216f1048482dc4962a5e1505bf87dfc11fe0ca706eb87c3c193e0cdf06df879bc659a1e3f0b7d87bec13f615fb0ffc821ac14d61e6b06b58776c3cb617870b6d825ac720208390b44830042ffe08e504f087e8411121e6105b0988142c6a177906c0832bc158a1def042087b8c116216770506980942f82161506a885aa4a07208c11f67830ca962b162d0f91820a490321fab0635825ac2d121e890435829ac1ad61e470bc3857ec7202096d047283274153a1745054985b8abc2b162d05ff967943dea65e50fd282784111216350b9a857fc174e0a370f4782e7c2bbe0a7f057f82dbc167e43e5046e824342c1a162304b6835dc2d7e16fb0bfc830543bca086b0b4a8776c2c16090b057c8294c2ea617ef0629824cc2c6657713d7489b2287cb0bff0f6e87fe4e98a0a1d06bb95796e87270a4b2f2c5a2411ca0bcd04f056796beca0c010b1682ffc13c208890b44879842e6a16b10472857fc174e0a370f4782e7c2bbe0a7f057f82dbc167e0d771c8087e4c2ff20b870bc387b7410d60a6b050682a743bb60c6b057c836042fde0841060a8c30ce5095f658600858b43e4616650fd2879843d1217cd050982b142f920d810fd5831ac12d6086b0535835ac3c8e17870afd85b8c12da0c9d054e82a4ad2cb0bff0bff913142bfe0ba7051b87a3c173e179f0aef829fc2cfe))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17013e0495a1412a61ead06a98590caf896183945799a0a83070c1b0b0d85eac14d60afb06838cb343df96683840085c8c182a3e9d0ba185a5466ba1de50b808fc8c19a20d4d067a8598c3e6a08ab06a98262a890708010fff826f411fa1e7d368193c0c15ce28af0b808585419a27102a781c7c8c2f5209e905cd87e6c2f560a6b066d8576c1b0e1e3b0bbc85b8c11ca1745041c5b40e3ffe0a513c8182b9c3da24503b4968259af2070801145785c042c2a710384008fa742e86169505ca8cd7419ea1de50b2a859043e6a0bd51f3887a2ab4071fff0ffc877e4140a0ce705738259cf90a5c038fb08969ad8071fff26fe82b74659a0afb0afd85eac1ad60c1b05cd828ec12d608e525fe87fe43bf20a05067382b9c12ce1ed13e42822c46d020ab90b7452ff687fa73fd8400830548afa2fc6a1fec30041b020a41107d99a129bfb0c010fff94bf42f560ceb0aed8281c11120ae1052085b0413d21f9b05358341c3dfa46fd057c82b9c3bf24afca37ec58b43e460b1304ce82df295fb0801145785c02a5fb162d0fff82e6c17b60a3b0f03857a413d208e50f7e8367486fa70fd0573877e4eef970fd860087c8c6d020c69061483604158a657d0fd55ddf6145a1fff057392df414827c092f3495a1296fb0c0106c0825a499321faaa1bec58b43e460a290414825b4158a16fb32bec798c4529457d8fff8fa747be627430ef28259c17ce1e0d1561505f610020c010fff9e6f49f7a17ab05d582bec659a1dfd04838341c160e086b0535879ac2fb61f9b049d823ec2bd23443047282b9c3bf228af1eb3820043e4608290b8082b142c2a0a130fe6825347e454fbd8b9187ffc3c0e09fd0efe8cb343eba16fb04358581c16fa1e1306668598c444e172b04b38294c140a160b3e969d372f37b0c010b1687a243ec26abd1966877f43c0e0d070bd5829ac17561f9b06c0857a413d20a292d5ec21a412d96abd8f9182bec3df617ab0535828ec16f61e070bc3823943f9a09fd05099edc2897b173505ec922f2b17b08011f198db7a917b7d3d05b08d7c43bfa683d0f30827841802162d0b7587bac2f56086b05d58296c15f60b5b06c087fa412da1629064c5f4f616c24bdd15f99af74d07a2dc10b1682bec12da0d6d249e5a4f642e608e4a49ec28b4847a1ead050a8350cac7a0cb7045b82cf4180a240eab1ec2814a47a2c0f059e95dc4109e17cf2ea482e52a47b2c0f1efb91832847b08010fa585b2c14a608d30b0587d4c2e0233f70b0a91834116d683d8b1687c8c193a0a9d04fe8781c160e28210bd5879ac1b0e1647049d823ec87da221304725af766be21dfca5eec35a44fa61fa136ee877f44f023e1306835b77615ba32cd0fae9803415f616fb0bd5821ac17361e070b0385ba413fa0d2904de82df43c2617233a6e82854f41a0a530b0585a54172a165505ea8322c3ca616530f9595dc42cc60b3d065b5d376145a1723250682cf41a7a2602ac6ec2ffc2ffe15ff05d3828dc3d1e0b9f0bcf8577c14fe167f0b7f87dfcfcba615d20ae878d4a53a162d0561924742f560afb06c38591c12da0c9d054e87a742dd21f9b062d829ac16d61e3b0fbd85fece119615da22e90576901a5c0cbf2ec34d482195e5d8400828b417fe17ff2b1687924a6da15ff05d3828dc173e179f0aef829fc2cfe0aff0b7f87dfc821a0d3524069f87488bb529d2e4e87e9415860c010b1687c8c18aa491d0bd582eac19d60d1b052d87d6c19b615db0fed82bec1b0e1df104b683274153a1e9d0b7485e6c3f36086b053582a6c16b6080704438291c3c764e8d0ff485b8414820ac10f8c85af4d53a0cf90412820e4661216e30f04832e42c256a9d85ff85fbc3bf251c4a94ece4043f260d870bd592472b93b0ac30b1682ffc923a17ab05d5833ac3fd60d1b052d87d6c15f60d870ef8825b417e20a1d064e87a742dd2179b0fcd8216c10d60a6b0f3582a6c16b6080704438291c3c761e1b2746823943fd20b450604957e416de0d770ffc9ab52923b162d05cd877ec2dd21e9d0f6e5f8762c5a0bff05b895bb412da0ac3050e83274153a1e9d0b7482e6c2f361f9b0bd5821ac14d60bab068d8296c3eb60cdb0aed8361c2c8e0a9b05ad8201c110e0a470f1d8e404dd1a16af0b448239487da17450462820e416de0d2f0fbc87fe42eb217ef0f629b7b287db1f230b718888415256ded8400828b42e460bff0f7185d1416de16c90f568a2bc11960ccb0b808794c1aa60c610b5485dcc115647f4ab76c58b415f616fb0f7d827ec2f56086b0535879ac17360a3b05bd877ec1b361ddb0b038791c2f0e16db0b748e4043d3a1edd05b0835f43e4608890f3085a243d12096904729cdb42dc60a130ba285f3410721623047c5cdb611860a92a9b6c5b743eba5a6d20b6975b6e4da67f4b6b6c5c8c18461e2b04958294c3ca6172b0b558778c2cc5496d8b9187c943d2656f4b0b6c7a4c644d416d8bff858d42e6a0b350bbf8329c1bae0cdf0f1f936b484d95a6d8bff82efc2e6a590cb936c5ffc2efe17352286509b62ffe32cd057d85bec3df615fb0bd5821ac14d60d6b0bb58306c2d360b9b06ad82f6c14760aeb040d8236c2e361e5b0bc3825ac2dd2390127d0877c47b821735047e833f416fe08ff064f836fcf2994dad8bff82bc42de20b71299682dfc2efe08ff06eb8327c19be0dbf2b9a82bec2df61efb04fd857ec2f56086b0535879ac1ad616eb05cd8356c17b60a3b06cd8776c2d0e1e5b0bc385b6c12d616e91c809c2b413c158ad8f918315418261ebcb856c7c8c19fa1e610b448222416c2620504729acb412d208390562823e43cc60cc2b596c7c8c2e8a5c850b7154cb62e6a085315a3974b2fa5b1e152896574b652260bdd0feb87a7c3dbe1fbf04ff825dcb25b0a053496c30547d3a55e52896c2e541a862c0f2bb85f8b610023a6d056a858545eaa0b0aab16c2ffc2ffe722d065387a9c174e17351c895c8b62c5a0bff0bff98834ba1a16353d2682bec2df61efb0afd85eac10d60a6b06b585dac1836169b05cd8356c17b6) (ReplayFast.packedGroup 6 0x1722ba39d41cce0e648730f82878143d6e1e353149521cee76608b6b839c78d4f92550738f1a9a4b2c0e709b106298254c14a60d53061982ccc1ae20b8923d9c24443fa17bb3844283214116d6bb38f1a9424a976738db04995cece160a7250a9d9c78ccb7b208d30b498250c16560822a6d9c78ccb7b208d305958ce528b670a2d062987d4c14a608d30bd985b2cdfe259e90f565face158a68932e215bace3e4616e311cd95ace5eee1786b359c2ffc3ffe16d50f1a9c24c14fe16173d9985d9472020d870bc385eac14d60c1b05cd831ac3df660b3285998f4c140a5a9306bb542ce17fe7f32b059c2ffc9e667f33b79991a4abe670829240c5bccee98a5a92a799c2ffc180a1df904e78d10c2fdd7b3384d885c8c3e460bff296996f4cd7a61ea504528301452ba09cf0efc87fe4140a17ef05b7835dc3f8a6fd30f069e0642d7e0d2f281987794182a08e51ef985d142c161e0b0b718294c3ca61e13049985cac3fa608b30f59835cc3f1616ab0b31835c41b1a0b3d24f493fa2b06715e904f4830a410523680a819c28ece03217ab041482eac90316fd386c385e1c2f560a6b05cd831ac3df63442ade9d8f4cd7a70bff3a629934ae7a708e50bd5828eac7a70a2d0b9182ffc3d4a0d2506028a574139e4cd306b6828141aee1e0d0b5f877947be6160b04858294c2ea61f4b0b95826ac1a561ead06a18370c2e0616632569c36f41a9a0d12a969d6e4c3d120bff2d299d34c3f8a7292a669d8034b1b974d385ff9a34cc9a7592d06bb5134ead2608a325429b432d1a708890600858b418aa16b1060d8286c2c361e1b0bd5821ac14d61e6b05d5826ec15f60a0706c38591c3ed617db0bdd859ec3c761f7b3b498216c17f608e50be6879343cc20b6106c082e448ca6565321f682a743bba09dd051187f94eae156538b16832741af94653b4498fff42dd15a5385ff82d6452ba0cd9284985abc1aee74530afc85fbc3da25792ba29c28b417fe0c152bc9829443da217ef1f19962f47be61f5305f28779411a678130b6587d0c3d5957938b588586c3dc20a6b22f156e4e9726429314ae52e4e17fe75930602877e4140a09cf0bf7835dca3265a92bac9c2ffcd25a3e9d3e49835dcaac609cf2d4985fbca3270c1b0f0d85eac3cd60bab3749c2bec10b63442bb49d744c3e455693a41285854cd094693b496835daf5271fc904b656a4e17fe16b10f689ca4e2fde1df93149cfa74aac5429386029f24e145a0c151f4e8e9344b2e0be53249c7d4c581e08d306a1884cad12708290be482b12e12708533f715424e100209b1041082014a4d249a30b058782c12160d0b05298794c2ea608d3049987acc2e161633053994f8c1ae15d138f1d87dec11ca0a130be65544ee3f20c00b289c30042c5a1f23066682624444208e5060987bf41b3a096d05be828a43f520d80bb09c30043e460c550b5887ac4191216d106c082e44108215e90bcd87e6c10d60a6b0b3d878ec3ef608e51b7985f32f027165305a98794c2ea6164b06c59cba2c02753230f6885ac2ffc708010fff85c046b1e0c20bbf1c28b42e520c610bb4826643f321de905de833243d5953e385c4830c4146209110ff885fc42e0217412cf15578e100261490b805178e3ef6082cbcf1c2d442e0159e38516823a43ed208d906e482f9419da0ad4bf71c2004136217230fff96d8c111a0a8d0bf385cd417b27763063b82814aec6160b04858342c14a6175304698314c11161633053995dc413c22fd3046785c04a1c708010b0a8375416820d41047482694186177639a198afcaaec76d0d293482084522608ceadb1c7ffcf24671a33dd19140c7d3a1fff3d318a5742ece666305739558e10020c151ef985d0c172a1de513938cd742e0266830f2087a4c19ea08230f9a878ac14a6168ab331c7b44a6464e42bd31c200413620a2d0fff8cfdc2e020c5304a987d4c581e0a5306a98234c148609730f1582ccc3ce616cb3cd1835c415ce1fc50f689390cc0461ed90fb387914174255e906649e7a2f7470801051685cd417b259a315f99168c7d3a33f7211e85c04581e3df306a18fd7acb4708d906e45168ed25a08b6bcd1d6da4d24559a386b49a4b4894549a399fb99a12e3471ea5069287ffc180a1df905028a574c94644a3057385d9c12ce53230f6885ac411621e0d3a918784417ce1e0b0ef2836342e0674a38f2987e2c1b6964a3a4519128e2e6a68a31489822dad14727d315f95228e2e461fff057385d9c12ce1ed129919d48c2c160a532d0185cac135608e70b318790c1a9a17bd068954c8e18361e1b2191c5eac3cd60bab057d8216c5f4d75238fff85ac43c1a23f305f35e48e3c7a168928915a48e2e46095327e28b03aa2471fff225e9688c16b22e5d056c83014f38608e73d11883ecbdd17a23a934962f2b4470a2d0b9187ffc8d86176706029b10cf386240f052196f0c15ce602327219e30c12ce0d3d32a18582c14a6423d36c15808e1836161b0bd5829ac19d60cdb0aed8361c2c8e1e3b31e182392b787172304a189b7c2cc655692f7458f0e18021f23057c823e4107217450b6085b8c87da1e7d05705e70e145a1723049e8278c3d260c230f15834ac14a61753062987d2c12165ee92ff887ab28d871fff2bc1820648c8678c30ffc877e4140a0ce705738259c3da216b13e428783417ce1de51dd35e30e2e461fff36219390c12ce474304f187a4c18460d2b225285d4c2c2a17c1048582e528e870a2d0b9182ffcca86160b0f058242c14a61e530ba985cac18560d2b0b319b90c2e796543aca1858542f820b94aca1c28b42e4644a533428254c1aa608ab3ac18598cdc8708ed24405390e3ffe16b10f068a21c17cd4643860d8786c2f561e6b057d8216c659a15e904f49f10e2f925c438fe491862d8871fff05289140c2e461fff0f6882b9c182a3e9d0ba185a54581e335d067a87794cd061f3504f189c8c2d1557838fff87d9c167a0d3d20be9b00cb406448320c187ffcc3060ae739fe9700adb07172b26c1d59243d5975838400828b42e46)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b5b85168232c3d5a1e350b0a82f945e9d7d5b8b2e8220c2dd96d5b8f1a90fd29ab7162d0f4e836742bf9655b84d89916ca4b64d2aacadc58b43e460d1b052d87d6c19b615db057d8361c3be217e906ac85de412da1e7d041c85b8c168a0b830f9e9a12aa4b708010516824cc16660a5306a985ecc12a60ccb33255916e10020ba10f2282e2418620a3106889be6c2f660a5306299e78abf37086b04ed5be6e10020a2d0b91823a4aed217410b808314c2ca6095305a9916cc14a61e5306a985d4c12e60db30b25879cc11560d8b05d482fa43e6a0d150b8e878642eea0b3d3f4dc35342cc55e9b8400828b418661633052985d4c18a61f4b06399992ad5371723053185efc8b95529bb1048ec02c5370a2d0b9199c6c195a0aad0bd187e8c3c6e1e350400826c4182a0b950b058242c1a160a530ba98234c18a609330b19829ccba561700b38dc2004145a5f6b350d9d86c2f661fb30639829cc14a61e530ba98234c18a61fd306b9858cc1a161e352d2585e543c920d490ef29786c14320b55060c5786e154a0c450f22901aaec3708010516823a4889259e904a496faad437080104d8828b415ca16e50f728307c16be0d950f1a8582c3c16090b05298794c2ea60933044585c2c2c6677eb06b882e8417121f550ff8828c2efd709b106c4830c41612170906ea56fae10020a2d0b91878d49296423d0bee87f74107a0c3d043182a8c95d61f410b808314c12a60a5306a985f4c186609730b0582d2c166617950ef291bac1742652b1ae051bae2ffe4ceb0f0c879143f194aeb840082e542c160a5306298222c2e020b4105ea533ae10020a2d0b9187c743e8217013e048314c3d5a0a530bee820f416161e35066a57dae100209b105168340416021de105f085f5c10621e350619858cc14a617530fa5831cc121608e92cf482e543e3a1eacb2b5c200413620bff0fff9172c15421ea10f388251c198e1e2705d3836c49b5608212bd5919aaccd70c1505ca519ae145a3e9d2dd587ab43c2a0d4306ca82e543bca09553fd5824ac1a560b2b0f2985d4c11a61fd306b9831cc3c661e19222482a9480d70a9105185feae8b5608230b9587a4c14a641aaabd5c34f4199259e91c7d85862b7571f4b06658294c1aa609730f15822ac7f2a0945059e878629b57174737a887834510e1726a2d5c5c8c46ce0822acd5c200418a60a4b38d5c5c04a3570b51048a87dd283570a2d0bd9858ac3c5644492cf4823a43d5a1f1d0b8e836543f861de504c15caaea1163f9505f2834f419920b030b765b2aea1163f95069e8251416061e930ef15e2ae18020bab06c38278413d60a6b0b0d8b68c75f97f2b851685c8c581e20270b318244c2c86474aa395c2004145a160b06858294c11a60c530fa5829ccbdd2664aae95c23a42e82752aa695d88241ae1752b8618954ae1b12452ab295c2a44b6e1452b85c4835c2f2570801211587d2c199616cb05298354c11a617b304b9878ac3ce608ab0fa98fe54bdd20945059e85c0451f6614906aa82fa43c31422b8400828b490561e2b06958cb1c14a6175305f28325418a60c732325520ae10020a2d25e597ba42e0228fb05f287ab415520d4304748208c2f661e93052985cac7f294bcb85169ad2ca11620fb064a878b419920b032e525372e10025ee90b8082454172945cb8f1a9252c1b8208212f748314c2ca60b530fa98294c3ca6175304698582c3c56164b06c585b2c859672cb063b9f24ae5971e0d3e4988fcc117d42cb8fff9fd2cbe960b0f05b387cdcc19620630528830547be61de5179287cd4129a1f74b065c2414f34609f6bfa5c7d7cf9255f4b85ff87ffcf9260a7f0bf39ee4418ed474b8f568220c18455b4b8ef28f49ad6970a2d062987d4c581e0a53046985ecc2d9659e904749d52e2e3a1eacaaa5c2ffc2ffe1fff0f1787d9c2e6a0d2ea4a5c2004145a1e3529349692c2c160d0b05298234c3e960a733325d67a48c9708e93d25c89a43d595a4b8400993c42e014a4b848482dc4f215524b843587bac13c1424b97d49f12e2c5a0c551e825b12e18020cc106c082e043c11644b8f9182b342dc668a504bd5a12e11ca0a3b0b1d85eac10d60d1b0523877c4149a1612a7c5c24cc14a617b32af159e2e18661633052985d4c18a60c732af15ce2e2c5a1f23062a8cb92871708010f1a949a44b2e160b06858294c11a6167305b987d2c14e677e30b805c62ec3164168a8c5db22c1801618b8b9185ecc18e60a530ba987d2c2e560d2b2db48598c12863ef6ad45c2ffc3ffe3901042985e1c2c2e0d770535831ac4e116c8b849085c841b01748b938482eac2f561e8911135e22e3c6a223eac45c2414160a1f0521005c22e2f5608eaa845d924c1459608b8afd8f7ea811759711e408cb32be1709b10f1a949a4da1a160b04858294c2ea609330b19835c417120a05368558c2e175617ab0f038bea4a2e16d0b9e41820029a171e050682826baaa170d2b0ba98242cda19790b8f9182ffc3ffe0c55360587efc2dfe0d63050b8214c2e6a0bd917d48241c160e28210435879ac2cf608fb041687f343c9a1e0d04bb82814a0e56c0b8fff99acc3df21e6506b29a3cc2c6a64f327f99aeccd9e61e052ff985cd4e4e60ae6aff9c2ffce4e617eea7f9c2ffc3ffe6bf3367987c141aee173504b35afce2e460bff30f985cd41aee0905058285fbc16de23df2f7487f04d2463081045187a4c3e0679c30b2285e34dad961f38b9187ffc12ce0905058282b9c19ce23df2f748314cd24628af05298228c3d261f033ce18591417ca3c2f36b65b3ce17fe1fff0bb385cd4139d64f385ff87ffc14fe17350bf35a3ce136217233a3982234191a0a8d04d1878d49ae61f050f02831dc2bde0c150ba887dd41496164b05298794c2c16165336865f5ce3bca0b110541826d29ae708cf32b99cecc18ed657385ff87ffc1042526924d18582c12160d0b052985d4c11a60bd30445828ac2c660a732af19438c2cc20dd50bea828543f7972738f1a931cc18a628af3491971ce14a60b0330b6531ce89a6) (ReplayFast.packedGroup 6 0x55c705db5839e3d8e55c70ba35fd9e46ce1722afb3c233cab8e0c76a7b3d6d9c3c825da6abb3c28b42e460cad05d19b09ab6cf0a2d05ff9c59c15064e670529824cc11e654c70fe8828cc3ca615f33ed382ce43fb21f6d21338347416b971678be587f2c14a617530499858cca98e1fd0a733c28b417fe0c3304f985f2c3c561fd1059c82e943eda17c30f0e82d7284cf0a2d05ff830cc146616330f198294c3ca61753046985fcc2be61fcb059582a0c16721f6d05ae878742cf21f250be15de9eaee20c5330398294c1b120c330fe85ae9e3ea64ba7846985b2cab7553a7aadd8a9e4aee143a7b15382782fb4f0a83069c5769e10022f550fff87b4c144155a7851687f4418660a3305298794cad4e15f30fb682db4167141a785ae85c94a98e0d1d06998f75c2cf156a7851685a2c14961f4b0f569aa9e3e6a5626a553c2e8417120d11225358a9e2c5a1f230b75877ac2f560d6b37935d29e100209b105d08ec02894f0b8d05188202414661e5304595c29e11e60af305298354c18660b3332935bc9e15f60d870b838dddaae4f09b10b918314c2ca6095305298794c1aa61e2b0b25822ac2f8616930f498598c111a0c8d0bba5949ea98e0a30a293c7814522579278bac8c9a46aca1e18a493c5f0c12ea09b4a893c5d0c1a720c791c34827cabc4f3dc133b85b89e1a0a3010a713c5a2cd44e098aab13c28b43c3a091d067a5e89e3e960ccb3513c294c1aa60c3305999531c1861422785a682bd2f84f0b3d0ef15709e11821700b613c28b42e460bff0bff87ffc155a0bfd0bfe87ff410060c030bd187e8c3f4e0c67069b85e3c18be1fdf06bf827fc1a5a15ff047f8785c10a60a4905ec85cd4bb8e173ebee3c2f042e015dc7b2e382ddcab8e0d5d06e75571e3e422b46b2e3c2f44140a64c6bce3d65c418d6096b0535835aca38f178730455871eb58e0b3306a98254c10020d5d24c38373c18621e05257487fbab58f0d5d06e7878141a0a1fef0bb790b1e136254c70518830c412221e5106b85531eaa5609b0b263c35741b9e498734a385dbc1a0a533b2b9d857f43c7a59472ba3830cc14a60c53304355d1e10023c8304d88254c1aa60b331489965c418d60a6b0bc39551c165e5dfb2c43915c4712d55478f919e064197a08930b715651e1b822912b4a3de91cdb0e08952bb88314c2ca60a530f29827ccf90e164b0622834e42fa20cf4bd23c26c418660a330f199861c14a61e53046987fbc12660b730af982cac3c0a17c3299d87c942d4a0da50afe834e4127209bd048887d241ae257872cb88990c13c1578785d5831ac12d617ab0535835ac173617870afd87ba4cee20d292a7887abadb0f080104d8828c412222c83294d5161e10020c5304999521c2e01498784d88362417125286b0c3c200418661e3305298234c18a617f3059585c042f860d510f92831e2d50f533b0afe859f44735528785d2835c497665fdabe43c5acc13e61e2b0f649eaec2f85548784d8915c4146278878488835c2b10f0c532b838294c2d4a1e2b2fed5821e100217010b0a8b20c16a20c331b4a833d2ae0f0c5304a98294c1aa616b304b9879cc139255e8a983df41c9a0e08cf36835f41e2ffe0dbf3683d56ecd2594d078fff956ecb20e692d04539241c2fcd590785ff829fcd2594907842985cd4820e097f34965041ebc0e1ed734965781ee40e6607349682c3c3ebe5762b303c58b43e46086d0636828f4bada573ab903c78141a0a7c070af7941caf80f54073a039901c3ebe79a2ba03c29bcf34554078fdf9e68ac80f09b10b919e68c2e1a0c8d05878227c949609e13eb9822fcbff716eb0f75857ac3bd617ab0435879ac1ad60d1b0f3d8201c11f617070ef883134550e1fccaefdc28b42e460bff0fff95eecc9f61fdd041e8218c18c60aff060b824bc17b21e353b7d9deec2d9e4efb86ae96d6aedf7080104d882e842e020c530b298254c14a61e5306a9830cc19160b3306b88362418621709058485f52c9f7080104d8828b42e460bff0bff87ffc89b60bfd0bd187e8c18ce0d370bc78317c3fbe0d7f04ff834b4165a15ff047f8785c165e08530b9a82f643c6a5f3b0fce83574e9b669bb05d085c0418a6165304a987d4c14a61e5306a98234c186609730f1582ccc3ce616cb2fed835c43e4a16a506d282e9412120c3105288794416121fef0f0296aeca6761e3d0afe826f4b7ea0be90f57828642f520a7d0be287d243dd2269b2cad53eeeefe255babbddc35a4cb7557bb8400826c4145a1de105f085f5c3c6e08310f1a830cc2c660a530ba987d2c121674692addcbb94145965bb84009a6ec165e092f256d5a6ee145a17232c9d85f743c7a0d3d0f1a9baeabd77408b33fa5baee100217010fa98234c2d965abb325d5eaee2d4a0938ad5dc28b4a5761ead042e9fceaa5770bff0bff8319c1a6e178f0fef857fc11fe08533c5d592ee3ffe1e172c6d5e2ee145a0bff3f9d87e7410ba1ead0aff85cd4ae757f3bac6d97cee145a17230bfe87ff499b5573b8efe8781c2e0e17ab06b582eac3bd6733bacb882782a6771e07068390cee2f560a6b05d582bec3f3659711c91554ee17fe1fff06a385cd42f4d593babed997d410020a2d0b91918ec187a658d048c832942c314e3b8b8d88e84ac770a6b0635965c28c770801051685c0418a609530fa98294c1aa608d30be9830cc12e61ecb0f15879cc115616cb2af485a94bc361de52fed9f56c3d5a085d36ad9fcaabfb70a2d0b9185ff43ffa17c2abedc200413620a2d236d82ec42f620b8931ed824b4ddb563db8400828b49bb60d2d376d5b76e182a1e94a6edc20041362170106298254c14a60d530619878ac15564edb0455828c42cba1ff136555bb6e5eaa4edb861985acc1462091104e451b6e100252db0b4f87e7c95b71e352c6d85c02a5b76d5b04008bd54100209b1061994a6a99b744a50fe15d36e152e16cf06e79136e3c6a66852c6dc28b43ea652690469821742cba2132a06dc26dc3cee0b77068b82adc116e0cb706ae85d64180a45caadadc2364c535))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x424f3bb15ad3e180a17ff32a7859dc849e554f06e0878fcda9f0bf526a7c78d41aba223eaaa7ddd8cb29d654fa0a79653c12127a4eaca7d8e3c3be20d1b0bd58781cf91e644ea0a7c3704b89e7a4f0484877c41a3617ab0f039913c2bf97a4f8bff878fcd49f17f524f39d25cd765524f841099c6ac49f1ef92127c219414ca588aae27c5ffc3c7e17610ef882834d7cd644f8ef882c6c2e36089b0435829ac1ad60aeb0f7d8211cff1f67710b7057e3e3d12570f0fe653e3e2c5a1f2339c582f8c17da0c070fc1829ac190d4b8f8f308e4e2e71f08c9062282ce2c71f15fd0f0385eacca915d8f840082c441506458f251b93d9c954d458f8622928dcb6ce1e5106a896294d01e0a530fdc827ccfb4d5e8faa6391ecadd1f1f23322585b8cbdae0d873cab91c5af51f1f2b04558794c1aa6164b04c587cd411e9428f85cd827a2f91f4ed704f05723e136278b70529878ac2f860ba53fb3830c43e560cab2ed38794c11a60b150b2585ccc15ea0b4d06b853c3e15060b11218755c3e10261e4cb387c7c8c18aa1ebd2c568204c11ca1fcd04c48aa1ac61f54370efe50c3e145a172338b39083c1a861e432f078294c12661f4b0b959531c3d5a16630fe885f941b1a74a305195783e145a172305ff830cc2f161fd12a639f0dc2e660b5d046985db419563c1d06da5083ee81e1fd105d29531c976617c2ba07c30cc3c660a53046985cac16566ff6b407c26c41ae258a50b998294c11a61e2b06559bfdefece17c2a7fbc28b42e461f4b0b9587ab416061662adfbc26c42e46095105a8903dce9ee0d430f21967dc93ee0a450b22835c42cc617330469832aab3ef0c830f819fada93ef09b1051685c8cc5ee0a530499823cc3e96172b06b887f643d5a7f670b31834e4127a178d0ef997d443bc562f78fff87b4c13e60d390fec82884e14d74f7a7bb9bddc1506717704f9878ac1a7217c30fec9fd9c94aa0af2a07bc2004136209111d805bddec8ee6976a7bbc26c42e460bff0b5282494148a164506b8824cc1a66173305298794c11a617cb0f15836ac195617c322d58598c19064ad305ae5a5dea4ee4e7738bbc294c11e6172b0fec9fd9c1a72356b0be1539de145a09f30f1582ce41a7217c30fe187db43fb21e9329db549de19061f0329db91edc3fb20a530b59827cc3d921e38b23bc311410020b51395b9badc19061f033f5b91edc14a60c330b809769c12a60a3106a982ccca98d47b7851685c8c2d160a4b0fa585cac936d53b7851685c8c19e60af30b7987bcc3ca60d530ba98234c2c9608ab056582e2c936f16630f5687cd41a9a0d150bba5fade145a2e030b915bade10022f550400827ccd96e0b3905ba835d42d9233430b805cadeb14a0a5304f99f69c3fb25da738535b2de100209f3059c85b2442f257270b805e2de100209b10629824cc1496170106b882c54844d7f3784009ccdc14a61e2b0be19fd9c3e5608ab0f298354c3fe60953219b5ccde10020c530bf990cde64ce1700be9bc26c42e4616850f4282614163e0daf04779b89c162217512893524de100209b1055085a843d420dc70be387f1c178e0c450f629e49acc6f0b1105419f0dc3f8648970fe8528dea7667c37051887f441aa25da6be1bc2e94a98e4bb30611530de2c5a3b770f91550de2c5a09e90af49356c3fda096cb41bc294c3ca60c33069990b1ac06f1f23062a832ec2d760d87042a85b8c2cfa0a34b3ebd2a5c100235272a639cf5c97af79e306185cf5e18661e3305298234c2e560b2b1f135b75e9df61e4ea6ebc5d5c4a9e0d96aaebc2eac18d6096b0bd5829ac1ad61e0728e35c75e16f608fb0bd5879ac160e4f16af6bc7c8c3e9a6cd6a76bc5bac3bd617ab06b585c1c9e2d7ad7aadd9e65ab5af45970fab5ab5e145a0c5d0f2e87ab2a5af7a2705a89f02285af084d2dab5f35e12da179d0f745b35e2dc60d870bd587fec3c0e0c3521255e35ed0ae49870fe1878ac16560a5304698314c12661e3322c385dbc1a0a160506e793ba43fdd7b578f6087c52b6af1f4d0b715ad5e3e460d1b06c3827843be216e30f7582934627e086b05235d55e18a660730529830ccc41179578bd58781ab2af09092f855a55e11b2656aa4abc2ffc2ffe1fff0fbf82f64102d7e5785ff87ffc1a8e0bd90bd35d95e2f560bab2cb85995e9a167856a32bc30cc2c661e33052985d4c11a61f4b0b958242c16567f6706ca8308c10460be504d9829ccb32d78578b2785814149d6857851685c8ce72e17fd0ffe85e8c930e4f970fce9b09a9f2f08010fe1878ac16560a5304698314c3c663c82a5cbc3574f32d739784d885c8c3ffe4c9722cb87c34111a0a8d04388268cba2e17e6a2cbd8a5cf32f71972d4b5665e145a1723284b87ab2e32f0a2d048a82d447e067a27271382f943bca1ead0f9a8350c8d2f335d067a5ea5ebd767c96ad4bc2004d52f1701254bc314ca1165c73107d58a5e10025c9727dd5f25ef38e72e6ae4bd56ec16a27a26a64bc36841801749785168297412ba1eaca24bc297412ba6ee8ac4bc2dec86761f7aa44bc78cc11a60b2aa84bc590c2e3a1663047487da43e0665a2a78bc2bec1b0e3dfaab8bc7ffc1aba1766a38bc58b43e461dfd0afe832f4117a167d063e90c5e2dc656b304b65745e10021e352c6d85c0410020a2d0b0a9485caa166d0d32b98582c121608cf052985d4ca676088b0fa5858cc7fe209d506ea82f941a821ead061882c7458cd52178fce83574ab7608cf046594cec3ca615fd0645826f413a94417851685c8cffce083d0f1a8305417aa08c1257382a2affcf5be704d885c8c111a0c8d28d5821742c961e5335ad56f9ef44e55bab5f3c346c1636171b044d85eac10d60a6b06b58781c15d61efb0423857f47bf66771226d829042dc149e78fa58332c2d960a5306a98234c18660b330fa99531cda1556e786c082284e1160baabd73c7f143be15ae7846087dcc95cf0d530b695cb9e7b826a86a973c5c8cab760a830fa58332c14a60d530f1582aac11567f670be18790c2cc60d8d3e135c39e1a9e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x754aba7fc2004145a0c530fa59e92af1ff0a2d0b91830cc3c660a53046987d2c2e560b2b3fb3929a48b560c232bbfc598c2c86266ca3bfc292cd06e164aadbfd4b5c967e0c153a4b82e52a6ff1ef52d6b820843ead7d7f858b935fca0fe6160a6bfc7bd43eae557f8602910bacaff1f2306168c0241059597fb03f87bd4c2fe08050bfa9fb7ac2ff09b1273f831c41a2e6e7f86029bd429cff567f0602946faacff09b12baf9b37cc3c20c0529289bd44ec220bb10fd887f3c1b5e0dc1138491124175617b30bd58294c16f60933172c5a1fe2e460c6304b7941fe17f26f50b03fc28b42e4662bf3f5f83014fdbe51bf2baf9c6fc3fba083d0631824bcdea21e35046c87834157e0d5d0ef2830547be6160b06858294c11a60c53053997ba495d608e8b8dfddb7ce9bd51bf84db879dc18ee425ebf5fc26c418e20a710bab85f5c1a2e1e3506029bd443c1a08d706ae87794182a2762b15fc200413620a2d05e882014fdbe08210b6a93cfc3bc20be10beb820c43c6a0c330b198294c2ea61f4b04859d25ce8d14f3f8b91934fc10c60c630f1a83574b67f0c1505ca92cfe2c16090b052985d4c18a609330b199b4fea98e646ea69fc26c42e4674df04b882ec43d461e3520ef82064e19e43a73d2f9ad7c1aba52692d258582c3c160d0b05298794c11a6168b0fa58374c2e16174b0615829ccabc6172f0400828b417fe17ff0fff83054afbe1f8d0f9a9f77c17ca1ead0b9e85c042f4259ab0554833543daa5a0cabefc7794fbbe098d0fe687a243be27d6f0fa28241c10d60a9b36255f77e18021fff066082d84a39e1df13eb785e043e8a09070bd09f8b410d61e3d05ad85a6283bf6dd70fe75fb7e123e1757051f824fc84bd76df84db95d7c3f9e08d9048f98b7ca4a261e124a583704ec2162df8f0683574163e472b11f95b37eabae27093e475d37e13621723212f87c34111a0a8d0bd8821c42d4609a33daf831dcdea21ef5051f835748ebe575fa1d39e97c4e11475fa50f858baf6bf435f0bfa828fad6bf0b7b047d85eac3cd60b0724e750d7e17fe1fff352f82064147e1e3532b99d25c12ba1f4b05298274c1616082b0b9e85e8419a9415f8f1a995cce92e08cb0b658794c11a6164b0fa99897af4bf0bab3cab93fbad4bf162f046c828fc1aba6a9ab12fdc6ac1001425fa38f8781c120e0d07058385c1c2f56086b0535879ac1ad60bab06758346c1b0e1647054d859ec10f6093b047d877acdd3e0bd10b6a9167c185a082d1af8837043d121df106269d67c879e0c3f26cfd4b5ccb3d759f8bfa877d4187d659fb56b99f5a8b3f1ef504f083704cb5e449f33b794b5cd5ae756f0fac82d843e5d6e9f9af8837044e124a9f0fdb59a7e3e460c2d0416823343e9a2540a54fc78d4c93e0c2d041687a243be20c4d043b8305413ea1de51d265927e3dea4d4ea24fc30043e461df10fa29b12c19820a4d0b66831342dc216e30f3e8289476320a930f1182c328e3f1dfd0afe9487c17a26f510f7a87834e23e270905d587eacabae4fef0bd5821ac14f60b7b0ffd825ece5de2a871dac5c47e13627c8f390f8e4e417e2442f061f9687c1ae20b331a938354c19966ad6ad0fc2d344f3a30aca50fc23648b95721f85b896d3aa43f6aef2df79907c874e0cb70fdb8236417ea541f86ae995aac83f0dc137f797fbc9ade0b7b0bd582bec1b0e67710fdb82fd481b55fefaeb79273adfdf1ef52d7753fbe18d6096b0535835ac2f0e15fb2ba756fbedbde097d238b943bc156e0cb70f7a87edc3eb249eeb6f7dc7bcf9de43a7065b87edcab5e08d9043b8203493df0d5d22e55c7be3dea5aef06e090e9c196e1fb7046c878d48b960a5d04ae82254152a6ee8ad77d353c3f6d6aefb9d78370485dd72ef8f918315416e25f8ea177c7fd4aedd7cef86009e3bc16f617ab067582bec1b0e67713bb75e3be3e460c2d04168204c3e26644aa877c7c8ce3ae167d0616820b4102608cd37475ddbe198216e0abb7d0f3caadd676fbee79655a8edf52d7356b5edbe3e460c550616820b410261e4d111085eac14f57d6fb86799ebabadf17ab05bd935be3d12082cbab7d2a5c9cdd556f8b1687c8cf35e0a2f065e822f4a5ae6ad7254b939bc3eb21f2f0f3e829f4862d4e6f8516911bca98e646f0619858cc3c660a530ba98234c2e560c7305959fd9c11d245ab19ca8308c2e3a4ff6b237d2f5c1001446f8516824cc2e660a53046985ecc3c560cab0474916ac7f2a7f670b8e8ee34184557af8f4487f32cf5f0c010ef887d1419825dcf0bc09473ae75f43a73ad798ebeb65e1f53046985b2c3fea6ad7254b5d6be3fea65aeaad7d7fec13c165afa1e7828bcf35f08d9296b9ab5c935f5e9b32ad5c6be17fe17ff0fff82dfc2efe1f7f047f8329c154e0dd705eb87c3c193e0cdf06df8205ca65e0965042485e243f1216770ef88346c2e36089b386785eac14d60d6b0f1782e6c3c0e0c6b0f7d8211c140a1dfd0afe99dc4195e1759399782b3cd65e1e3ead97df71c10016b2f86ae82834a49d732facb8950daa65f17ff2b6782dc417e2452f3a97828142ced752f8bff9571c180a0acea297c5ffce79e16772ae382b3cc05e43a70f17878fc2ffe4c2f2f748314c12a61f5305298354c11a61ecb0f15822ac2d9674973617970bcf85f71710f37570be160a320ab617c7bd4e5554c2fbc1782c1464161ef52217c3574e0e5782f8bff879bca05e1ef506ae9c5c2a05f0d5d2474580be2c42270920a482eac3f560c6b2aeb85eac10d60a6b0f0382bac2f0e7f8f0afe5cf3ec39e53cfa80698f3e2fea4596a1e7de22cfb9f52d73a4b5773e2bfa49cf0bd58356c3e320c590b7087fa415d6086b0b2d5273e15f60d872ba75473eadce0c00b0e7d4034aee21f53046985b2c141a55bb254b55b3e2ffe58cf05679571c2cee0a052806828348b2e0dc12bb88314c3ea60a530469878ac2d9655bb3cd19149c3bdd58cf86009ad3c19824b8eb867c346c2e36089b0bd5829ac1ad61e070f7d8211cae9f1dfd261b857f28e9f170506c182c8ab69f) (ReplayFast.packedGroup 6 0x93a0e9d0d093cc6c193a18f1f92a5cbdd1a3a18bff878fc17ea788afed0c2364f255bda18b058242c14a617530fa585cac1a567f6722d58308c404e088326c1696862ffe7c2ee2d0c5ffc17a20805565087d9416ca8ea105bf823fc19fe0ca706eb87c3c111e0c9f054f8337c15be0dbf05dfb3a84e35e1f9d7e50878fb9d4317ff739063a8617fe1fff05248599c1ace0b670b7387b9c13ce15e70bf387f9c182e0a170b0b8785c122e094771508779c1042dc20f150c7ffdab021f9d0ef3bf2861042fb80de50c5ffc3ffe0d47052482a9b5943080104d882ffc2ffe1fff4f9087804120216710f388251c198e0c270f1387c9c194e16a70f5382e9c10ce0bd9042985cd56e021f9d5f9082084164dff21ce8082c9b7e430b2705069e22b3e4317ff7d9082dfc11fe0dd70f878327c19be0dbf439079c862c6a1e3f0410ba0830e4363af29e77ec872642170d0b6b8343c3e3e175f043f835fda64208210b1f74c86c79e163ec990f348419ca09570ffb8287c3ebe09df0fef98ebd5a41ed21b1e78797b5a43bd810f2f73487f2420a85062b877dc2c3e089f04cf8317cc75e63cf068f7e487824216490f8b82fdc101e0b0f0b4785e3cc75e9120d890c77f4cafe15fcc890c7fd4a5ae7ad705077048617fe1fff551085784112e0a5706ab87b5c106e0c370b1b834dc166e1e67042985cd417b2d5810fce87fd4952e5b2f3ccb87d5b54431fff56108599c1ace16e704f385f9c182e1e1731d7b10043ffefb810ef3770863ffe163574108779b58430bff5410858d4901a64f30b9a820842bfe0a370f4782e7c2bbe0aff7410760862e0a0d8306917a0862fea5b7ed410c2ffdbf8208530aff828dc3d1e0b9f0aef829fc15fe0bff059f820850f01dfc1f4608303c3feacdc175e082ff4126e085f0bef825fc3dfec600d3e0c3004db9a16e10560833e377830a2d0b91929a4aefdebc18babbcf0357830bc504a8829843e11f3c1851f8597cb65e091f05ff82cfc127e173f56e087e74952dddc185ff857fc15fe4a96d6e0c2f65a381cdc185ffa07043f3aa5c105ec857fc146eb9c0d2e0c2ffd2382576754e0ae706173e15df053f82bfc8edda9c1e8e08217c2fbe097f0f7f91dbba3830d3f6ac06470617fe1fd7051b824ddab0181c18bab8597c2e7ecec1048f828fc127e5a96e760c28fc123e093f0400acb04155217413b7f830c418661e3305298234c2e560b2b3fb3916ac18461e4327fb6cb07c58276ff5160b0b03c58308d924d768b06f1fe3482e160d4b5c16a2756f06188369418660a330b19878cc14a61e530ba98234c2e561eb3063982cac7f2a1f69061182c0c1b9198c185ff82cfbd1830bff0410bdd042db20cd905ec857fc146e1e8f05cf8577c14fe0aff069785abc2fea7dcf33c5916cc9f166d3efba0c2004145a0bff79a08792412920a8f0f4782e3dab021f9d0fb4829cc11a60d0b0bfab3903e683bb8149a085f7dd5019341851685c8d6a820bfd0bfe87ff4174617a30fd1878dc13fed5810fce85fd4f1adb5418b91a650417ba0863063185f5c3dfed5810fce85fd5820199418400826c5cc821de105f0831c414e21fd7049bb56043f3a17f50418830cc3c660a53046985cac16568e40e720c78d4ccd58e4199ca9195cfece1e1527fb8308bcc83c2410fce9d25c3e960ccb0b658294c1aa608d3061982ccc3ea617f53104b890417126d0af120ca1a46482dc00e120c26c59f0209710bfabd10598819c41846c91cabd88317510ba1831e39883080179c085c03e8830b51048ab21043bca0be50f1a908f4c9e23cc10b058350c14a6168b05259cba390830a2d147d8cb1c518e160b04858294c2ea61633164182e94134a0c230474833a415da74fee7c0c26c42e46fb81044683234151a087104d185fd482bd8781850692e5bf70317f53ccb6ee0617fe15ff051b82e7c2bbe0a7f057faf603e7031e3529346ce061a36089b0bd5835ac16f60847061690b5c1059bd818bfab360414a60c3331049a93b9b030c530fa59d25c967e2596eac0c2004145a1fff7540adc043c920949046382b1c2e2e089706b382924181e0c0570c087bd42fea9680f0c0f5a050302e6810b9b60606aebe1e0d067b8583c11b21e35060a835743bca0b69124385a53ad03e6814b40d59fc2e6de6818410878d41aba1f6905398234c182a0d0b05ca7aa0610020a2d0fff82b942dca1ee50b138249c3cae0c1f05af85b7c13ce0a490b2f830141abaf4817b8082835d101f4818f7aba204176e1e0d04af8f7cc2c16090b052985d4c2e560d2b1f137a2061362082106ca8582c3c16090b0f1a8294c3ca6175304998222c2e1616332a639dfac14620d710bf887fc43ea9f701b7a882edb6e03080104d887ffd1a0216010650859c43ce2094705a385a9c3f4e0a490593a8c04180ae3010bfaaf405c6036f510ba368c063dea0c05768085d1d7a03082126a7774063c6a6ddace80da55c1b8ded01abaf8371c11b2541ec680c5c8c3ffefe0105d185e8c3f460c670f1b834dc19461e17052485cfd62021ef52bb38301441f6206ed880e0404100a08210bfa95d9d82031e352d9f60406acfe0b76ff00c7ffdb80216670b7385f9c182e0c05790063806949627e30ef86d8061802162d062a85fb43f020814e300d6cbc3ea64a97046985b2cd5ad9a018f9182dc4149a16091dd89912be403e2010fffb480617ea1de6c900c28343bcde2018fffa0804ae2e1de6c100c7ffce0e61de6de00c2c143d61dc0185249325cb2fe15e1052b87b5c106e7d7f040294dfcc75ef8016200dab5c3fea52d6fc00c28b43fea76ff23ff987fceffe0c330519878cc14a61e53046987d2c2e561eb305959fd9c8b560c2305769665aefff0c31040092a5cf3c547ffa6cf82004c3fe0ce90fb482364132e6b5f041682534cbfe0a530619830c42e826a96b2ffc200418a6168b052585c043e6a17410fa087dd2c3ff17b306398294c2ea60c530b19991baedff0a2d05d282694a98e7c37049982ccc14a60d530bd9878ac19960ce904748208c15da))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x543706e09462c12ce1de7050282834e72df4318fff85d9d8b42e6d0ca18c7a24105a0b7b0fbd823ec2f560a6b0f3582eac3f3615eb75e8b9f45afa2a6d162d08281411ee1ec706e785b3c152e1e4f0fbb8353c2e9e0a0d342b83704aee26ba7335975f4793a27a0154e879f4619ca1e2704ab87fdc143e1f5f04ef87f7dbda1ebd1c368b774419ca1e2704ab87fdc143e1f5f04ef87f7c2f6e0a0504f083705da41ddd18600858b4e676164905a485d24198e1f1705fb8203c161e168f0bc787cdc2dd20a0506e0a448333a30dc122cb82cfb53a3f6e1045b727462c920bf7040782c3c2d1e08f762d0830143e6efad106e09b53c141dded185a7830143cbeaed18f1ab3b4617ea97a0c768c7c8c18aa36f2db68c2ffc139ea6d17368ee145edc1a6d185ffb1684139d86d18f90beb4611122062dd68c30b4105a098d04a6a55441abaed510f1a830143d121df1068d82c6c113617ab0435835ac18360a3b053d877ec3ff61e070f4382bac11b6097b0423ac4842bba08010b9187c8c182a0acd15438b6b43c267d690f8985c4c76320dc10472827f41a460cb50422878f416320d0305da82ac43f4216e1052887a641ab20d2969a88294c2f660aab0474836943bc616630f95822ac3ca60d5305698254cb84dd351851682ffc1116168b0525828ac3faa1f350fde82c742de9ed518466877c41a368d910bd59edbc3c0e6290caa8c7be4120a0b050b7787ebc1aba7b40dca8ca6bc3cbdd95185b8a054592a209051e36725465e4ac1510b0db664414d61e3b0fbda68041859c151918289f8b02a30dc10f2f83014da9dde5184c887ed33ca31f2305ff87ffd70a20bfd0fb18238c14ce0b3705c78217c2fbe097f0f7f877fc122ecce10429a514558a2b2513d008922364a37a41041683014849edc511384831ac14d6171b1fe077146474231af10317b1466f4e1df0d628c26fc3bca0c0506ae82035a8a382e11ef9651463dea1e0d04df87794180a0d5d1be36e146992e0bff0fffb81447202085306c3858dc2c2e17ab2d4589e03c0a30bff0fffaae4567220a8506138315c2cae1df70b0f8227c133e179f0f73b1e44c3c26f5105fc82ebb8f231ef50f068347c2e3edb918ef2830141aba3d26d5c8c7ffc13ae1fe73d009103367230bff0fffac6442cce1e6706b385b9c13ce17e7060b8585c3c2e09475170b33831b23b3810f917d646b4960c5304a987d4c14a60d530469878ac115616cb3f95766461836161b0bd5829ac1a360d870fbd99a7b6323e1e16670bc0459022a8116ac087e7554229d11677087bd43c1a869105828afcc6be241496b48f6584652a67a1068da0c4416358691c14883014e43e424f34a4877c46be217ab058d85c6c3ff6086b0535825ec3df62a87194a60a4616e2230520a4b65843df20a650482824c42e62821116a385bac3dd615eb0ef585eac10d61e6b06b5879ec100e093b0b838aa1c79da098d052689e849bae7c4b0bbe879f43f42b3116d88a9c4463f68b1104638243c2c1e3a0f0f1a8305465720b4d12aa69c4610020a2d05728257c150633c6ed88c26c42e461e8506c28bda4163d8b11ff9091d7c885db31184b785bdc14de0daf0bd785f1c885d83118bd5821ac3ff6097b154367447ac22cd110f06a3b839a23162d0f91ad84416e21f4504f085bac3dd615eb0ef585eac10d61e6b06b582bec1b0e1647054d82d6c127617073e94827f43dda0cbd04b685b8c153aee111ad68b253dc231ef9043298da47aca2bfd05496d846c49e6360eb08c2c14c3c20d4515f98d7c43c1acd610f489052479da16cd194a6a8466be23dc106029c87cc6d21e0d1c9cbd0457822fc116cb060846689e176efe08c29944a39bc118526827844f421eeb0b3e821ac100e7c4afa08c30042c5a1f2304f087d142dd617ab0f9d9ad5c3cc61f4d301b85a74f6ada81185ffaaf839023090d0642b1383e0230bff0690858844e120bab0fd5831ac2cd6096b0bd5821ac14d61e6b06b58326c14760b7b0ffd8781c11761ebb04bd85c6c1576178706dd857ec116afde155f0c2e9c146e1e8f05cf8577c14fe0aff06028357417eaddc110377f787ab0224c113aa87e7476b20c055af082dc4849edd60daf0c7c8c3be22a87056687d143cc60c93047282414160a1f3106989a1fcdea273410afb82c7c17ea1de51b6b7878617fe15e105a38225c14ae0d570f6b820dc2c6e0d373ebf73b86c3c28ee186029d843edc30bff0fff85cdc1aee0a7706db85edc2eee0bb705bb826dc1a2e1e77063b87d1c162e09670ba38214d99c217355170f56043f3abce0c170c28b57b421722de70c301417ea7072ce70c7ffc18920a4904b3733863f6e1fff4a708779b69c327e318d785ac329c30bff2406ae384167dc4e1bd0088e84f6c267a0dc70c214c181e88e154707a386f6c21df0d470c247c3e7e6e7ec470c9a1c121a0b27048f824fc2e7e165f0f9f83014fdbe1f9d76b089c242c421f31059882eac3f560c6b0bd5821ac14d60c9b051d829ec16f61ffb0f0382bac11761ebb04bd8581c2e360abb0bc389304753216cd6eb082dc4550e1f450f04775863be209893a457b586e43e956166b0c77c41a367fa90b8d6d58611ca09790f5c6558617e241496cb082414160a1eef3840821bbb2c3162d0f918d7c44f0217ab0f3d9e2ac652a0acd0f89827f43dda2dace0b0c2ffc2ffe1fff05bf87dfc11fe0cff065382a9c1bae0bd70f878327c153e0cdf056f836fc177e08170b3b8212570c20d651c808361c2f0e08470bd5829ac1ad60c05060d831ac113627090f1f8357598c21ef50f1a90a4b98c30c010f5885ac417eae4614a30c5a449b41e4618bff96b243be216350f68bc18370c317ff63d0858d43c7e0d5d0602a218617ea7c92f830d8a4c3bddb0618444822c3a0c30bab063585eac14d60a3b0b8d9eb9c11c9bfa18b9182984e7ea1fd5377485ef5cf418fa18f918209412f240610b7165e861aba7c92f3d0c598c1b1a49e8e3d0dc6bc3f3a0c0551d083704e43ed3a105f8bce84b85ea5a0f9d0c5ffc3dea) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd6d0ff682adc16fa1ee90bac85b843c2608930694825a412120b710472afc24108a0a390fd0ba92492da0d253c45956ec3e960ccb05298354c2fa61f330b59825cc15560b330455835c49fd21662d324c79ec12f617ab0435828ed7d621fab2cb87a9263be21fc504f083704b2e20b210fd5821ac3bb616070fd08cd1c111246fd055b82be41a521f9905b985dcc14a61e530b058232cab760b94d224c300410220c11041bb0124162e1f050f908d7c411620c1b0f0d85eac3cd60afb042d8cb34c61dc0498502bb5c30093bf8948f8834fb7f1317ff264bb3e2417aed9f10fab73e262ffed7896cf882dfdf261d789a80682ffc3ffe8b890fb28e40410a60d87057f8585c2f56e8b1240689e0317130bff0fffa4e243bbeb3f0c9c4c7ffc3cbe0d1f0b1faf624901a1de6dec4c58b43e461fff0507824fc3bce0a496d58a4424b12e533b5eb8ac424145ed0896444832d56512175105a8825443dde74a704f09022cb2e2573b0afebe7c417561fab04b5878f42f56086b06b5828ec3ff6097b0b03857ecce1e677104d6835b43e5e0b7d0bac8224c11ca08452c528294c2d66097304e483463651309e105168370481165971296b9389cae760bab0fd587cd42f56086b051d87fec12f6670f06b687ab41a860d153c09833d41496164b05298794c18660d33369f7222613c2408b2b9da0fc42bf9d089851ca24243dde5bf75f8487e749e1e9508df84c58b43e46573b0afebe7c5861259710f1082eac3f56096b0bd5821ac1ad60bdb051d87fec15d6097b0b03857ecce1e677104d682df42dc2089305b88d7cc11c9c3099d33afac4bc4e17ab06758336c2bb60a07041c91bf54f8208890fe2823e32a1378ff7fb89389cc4120c31041887cd481ee7c37058a967dc7b3a0cf4c484c5d442e86d608d884f8fc481165d6cc884c34143c0a086f0f7785d442e86d6090517b8fc43f3a4db3331ba80259fe24bb32163758261002c3f10622af024eaae4e270f9aa4824122217013c5b82c5414a60cf506198592c547e42c6c904d083c10621f030641830cc14a647b6de04c28b417fea0095a049c59c841e55a706419069b6813080105ff82444bb4e78b704a08294c186617cb2e478320c2c720b5d053c87fcc18161e53046987a2c1a966aa6d004d36cc7b3acff10f158294c2d161f35067a82c54bb4dcff184d8916ac10460cab3d4782e9411a60b4d0fe885cccf10dfbf18fa58332c14a60d530f15822ac94d23f94c5f8c77c486d21efad9f8c585c1492480d555878fc6874e7a5f2cb870fc6188a5d8ec1f8d65c43c420bab0fd5831ac12d617ab0435829ac1ad60a7b057585e1c2bf672ef3fc7717c6169a09510fba7e7c62f0e563b37e9767c617fea9f1057fbe4c353e31fff6f788305df261f1f18fffb16842ecdd1f1e2d09b3cb23e30bff0bff87ffc2dfe177f6f788285b7de317ff40b877bc6149217354d787bbc62ffe0b7f2add73bc62f561e6b37497dbc62bd2d8b104f475bc63ffe0d050f028339dce620ae6c378c5ffc3ffe0b7f0b9a8305b35e30a2d0b9182ffc2ffe1fff76b887cb417ba1fdd04d3820dc2d1e099f04ef821fc15fe1eff05bf8305c17b208534eb882835b562e0f106828781412de0bef0ba885d0c182ab0f15d589389c3bca1f3523bf833d361e357713bd382c44f025e0f1ac4b94ced7ae2bf717fb8c370413c1bf71a59fb39043f3a573b0afe827842c5a597105d587eac18d6096b3d2f85eac10d60a6b06b5977ec17360a3b0ffd825ec2f0e15fb05a899c3ccee21fed055787ba418c20d29220b6f5c62dd6765717e9675c78b4216cef6b8c2ffc2ffe8e710bb28e4041b0e17870bd5829ac2dd60c6b64b882b7c10a61ddeecb8c2ffc2ffe1dff0429833fb92e317ff0fffbf9c410a60aa705eb8223c102e733b40b8f1684159dfe7185ff87ffc2f4e163704c78585ce676a6d0c738c2ffc2ffe1fff6d38877fc3bbe16ff0fbf8585d4da209d95558769c788e2c5a10b4b87b3c169e295d05e7823dc1b9e17f56d189165caee20c5304a987d4def620a5306a98234cccae1e2b045585b2cfece55bb0411aef041845c47186ec828350f621e05543887f7d9f6216eed438c28b42e46e9b105fe85ff43ffa0c03069b85e3c13fe1fef30c3abec42f825f3b0fce95d9b5f6361c73c6b73ec7ef62577122cb7dec618a61f5305298234c3c5616cb2add9e68b0f631fff79d88799c16ce15e7050b8785c122ea9b1342b7cec7a7621fdf74d874ec7eb621f9d46d8a0ec42f1ec9b0c1d8ef6c41a6ec9b0ded8e76c417fac9b0ced8d7aec5f5266073b2b8781b1b630c6764d87d6c6992e99b172d8834ddd361e5b1e2d885e3df261c5b18b1687c8cae760a3d2ca39a15b33630bfd74d8d165d536353a764d8d165c952e5770f8d8d5dc418a61f5305298234c2c16178b0f1585b2ca60dbeb18b1687c8c17361ffb0af4950dc3fda16fb0f7d821ac14d6097b0bc399c3c197a171911866eac6967edd00ed58d7aec9dae55d7399d6aac617fe1fff0aff82e9c2f4e0a370b1b87a3c131e0b9f0bcf8577c14fe167f057f8585d6da20d692ae3835dd51621ef57258652c62c1208e4f258c2815318245972bb887d4c974eddc0ec58c30a410524618f458c2ffd33a1a8b185ff82cfc140a0a0d6f98820b416f608fb0bd5879ac175615eb399d6fcc617fe9f30ef98c25351e619f3186828781416dee7310bf763cc68b2e0dc12bb88848c112addc0f398c2834e4e655bb0fa58332c2d960a5306a98234c18660b330fa995dc4858db33185e89bd43a663162d0fffb64c414da166d05fe8219c126e0b8f042f85f7c12fe1eff048bb94c56a630bcf6a98f16853ca2f6e0f298e1b442eee1ff50f9fbe4c6140a9a3122cb764c617fe1fff4a188599c1ace0b670b738279c2bce17e7060b8585c3c2e09477a18ba8c4185a082d21b082a243bce0bf553189462c2d6266b30fce91e434c631fff04b3828143ffe1de76d18dce5d346353a728397a8c63ffe0b7b0fbd823ec2f560a6b0f3582eac15f61f9b05838cb343bfa) (ReplayFast.packedGroup 6 0x27810bd582eac13c21eeb04f5877ac10d60a6b06b58201c3f36170715916aa6618020bab0aed8bc8c1b01b299d30c85ddd6c521f3ef14ceaac54bd20a3f05938303c123e17570b9f8597c3eae163f068f8283cab8e93190fdb652662ffe1fff047f833fc194e0dd705eb87c3c111e0c9f054f8337c1b7e0bbf040b9571d26321676f04cc5ffc3ffe39016cb88361c2f0e17ab053585bac18d6d71905eb8223ce6760816eb8cc2ffc3ffe08530aff82e9c146e16370f478263c173e179f0aef829fc2cfe16172ae3835dd26330a0567c478c6618020bff0fff87bd5f8329a195a8c826042d8e098f0fc782d9c10a6da18da8cc2ffc3ffea9190eff85e9c2c6e179f0eef859fc2c2e55c70ffa835db52331fff0429a78641a4e0b570f0f8237c107e15e70f2faf8642fea17b6df0cc7c143e42fde8cf0cd325c3ffed2010f91b68643ec608e3059ba98643fea1776d30cc7c143e4286d13d0088e85d1c1da19d2f4a37a3343317ff0fff833fc154e0bd7044782a7c15be0bbf040b9571c2cee17f528067f0662ffeebe9560cafbc5d833c16105676b0663ffed8190429b10641a4e0b570f0f8237d503215e6e20cc7ffdaa62176704e3b6fa3b0330bff0eff8777d6da1a8198600858b5b7d20ce50f138255c3fee0a1f0faf8277c3fbe083f054082eb42f5a0b4f62d085eddb2a21e5f5d6882dec2f560d1b0ef8b1fa717521ef90482ae5442ddddbe9ea9882f3dbbd1ebe9860082ffc2ffe1fff04c085b1c111e098f0fc782d9c10a6a5e905077f7a71752c9511c9c777a7bdd2d5310b4bac2a43fea08b6c6f4c347c2c7e1f5705079571c3fea1fb6d2f4c26c42e4690e904b882a143d0a098506c28209c10ae0a570afb82fdc183e1f1f0b4f87e7dbdd255c74f7482834136ddee9ea988793b3dd3162d2ae3826dc140adab15a7494cecb12ebd715884938ed94d21fcf060abd3a4ae7615fd04dea992413c20dc12cb89136c17560b510bd582e6c14761ffb338787e8416c21fed0b9787ba464d20d292d737d3a6811609e0da74c34143c0a08ef3e9b830542ea217437620832d42fe61ff33c098294c3ca657710b058232cab76ce40c874c2004145ad469057285b943dca09e50b568589c3cae0d5704078587c16be175f0b6f82f7c1402172d5a34835a4e1ce0a050506b6ac43c6ac9690682878142f5e0aef72b487944138a0d890ba182d358be21e4b04a58352c1aa61753046982acc17660c0b55e0826a42cf1e5698ba885d0c19ea0a4b0b258294c3ca60c33069997a3c4081c969a99d9625d7ae2b1090417938ed94d2b6692b9d857f43c7a09bd573485d54131a57aed734c2c2c14a6088b0fd082f536cd317230fce82b748116169530068582cbcba1fa1052982cf4c3ea172b3f4d729a7a4d21df16444831343f99d2698f91a71a4550e0acd0ffd87c4c2f5615fd057d8cb3338d31e7b04bd85eac10d61fab2cb889e0368d3d53106a7751a6100209b177d4834042bc20be10ff0829c43e2e0c570b6b85f5c3c6e9fa92ae38345c141a0a052bdd8370452261e050bcb830542e864696cfd4f54c4152defa98600858b50752164905a485d24198e0b0f0b4785e3c17eadba8c3d4c7c8c3cc6167d212576ea72752557f047b7aea63e460c55040987af31753090905b8b4cc36753f7b12f749c62b2753c3a90f8287c844c99c3a9db1487cdb0753080104d8a92a43c020aa10b50826843ce20b47061387c9c2d4e1fa77254835a4c1ce0a0d0502bf2a41a0a1e050be3a3aa48116597171f882eac18d6096b0bd5829ac1ad61e070bc3857ec3bfa15fd0f1e826f4cee24936c754d9fd4874e7c8f0f1a8d7c43bfa15fd0f1e826f4926e0b617554956bc2e4deaa98ef282a0c11aa0b0b0b858294c3ca61f4b0b95824acab767f6706117f2a6a676bd710f1a827841b82408b0afe826f4447e0c152add885c417a9e4a9ea9887b1b4953d6296a9885b3c3eee08cf06678253c2d2ee0a90f7aac2a42feaa9d0d854d878566621ff90527782a7ec520bd15714bdca43df20865053282414160a588b599882fc46c8df729ee949b37d265227090b1082eac3f560c6b0bd5821ac14d60c9b05bd8781c11761ebb0b8d82aec2f0e24c0c994ddd8df2523dc10f068b7041a36d96133d0774a7725277631af8be4a43c1a4149429489e742bfa393913c085eac1b0e308cc294f3445ad21f929e4a898d837253270905d587eac18d617ab0435829ac14760b7b0ffd8781c12f6171b1dacb758416e2be298f918aa1c159a1f451dd86b8a6f766630b1384b2043ec53a9d15b14c2815b4e1d6298400828b41ad2cdc90f24825241a9208970efb8343db5625ebb0b1687c8dc7e20cf743e4a80a4a67658972b9d857f413c21e3d04dea9924b2e20bab0fd5831ac12d617ab0435829ac1ad60a3b0ffd8581c2f0e15fb338799dc4135a0af705be85d64112608e5042287e84ac1a0a18d014c34143c0a16f70f7b8311413c2597105d5831ac12d617ab0535835ac3c0e17870afd877f5879215fcc3e4c5bac3bd6bd710bd5835ac1a0a1e05057d8361c2e0e16f70f7b877f42bfa0c4561e4c78f4137a6771057b85d643d8a0a191ab2836639b930bf552e4b27242cae089f3d90a3d241b6da5c98b868275c10fe440d2c4b87be43e0a1e055438829db939309b10b91bcb24111a0a8d0f6b85efc3cfe5f670502b6ac43c6a5ebb71f8b9b254d9209bd0afe8781c2f560bab2cb898e3bcd930dc178d869b26b1b644db0b0a8275411160c8b05298794c2c1608cb2add9b433e593a4492ae397aedc7e2a0c90f7c834143c0adef105bb879dc196e1eb70b5b831143c6af4c98b91830542e86629319ae956eca5ce84c98fa58332c15960a5306a985d4c3c5608ab06c59fd9c3e6a17c30bba87c0cfd35a0c9a99d9625d7ae27a972b9d938ec2bfa1e3d04debdd251e930a054d787dd2616ee1e77065b878d4182aa64904f0826c42c5a17230f9183704b2e21e2105d587eac18d6096b0bd5821ac14d60d6b05cd828ec3ff60aeb06cd8581c2f0e15fb338799dc4135a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e6b05d58346c15f60a07054d8201c3c761f7b06838216ca316344304f4857a48c860ae70fb3877e5f7f20c4d04c887824108a0b45067382fd5e991fbf98b16877c4ca2655130be6825b5d7520d9d0f7e7cfe618029df928c587ac42d62b97905c88346c1b0217ab04e090a3b3bf31fff05d587eac18d6166b04b585eac10d60a6b0f35835ac17360d5b0f6d82f6c14760b3b05dd82dec3c0e097b0b038791c2e361e5b0bc385b6c1b7615fb7b7c877c535f21df90ffc82b9c19ce1ed17f3c7dbe63e460b710626826442f9a1eb1056687c4c116a1efd5b00b794335f31f230ef8a5de42e42d2f90b128262582f1d2f98b1687c8c3ffe0c5504728211581f21f67747c85b8c109a0c130ff185d143dfa0ce7045a82fd42f6af4c9040a8307415ce09ad0f7485ea416f9e8f98f918798cac320ac50bc185e4418520ab105dc87b441871c0f98b1687c8c118a16e30666bdde415261efd045e85c64f9adf7798b16821f4f5268178cbbcc58b43e461eb10b58857a42f220c89054482394ed260ac50b7187f2412da087d2a1c74de63ffe93798bb383015eaf2c0790f6c87d9c3ffe1de72b8ba71051af1ad7985fabf6849b958d7985faa52e3eaf31fff0b1a8779cae2e8860f2bcc2f642e6ab278e2bcdf95caa76b278fcbcc5fd50091b979b27483003b2f30c1504fa9125c7be6160b4e208294c1a4a0c532f7490e2bc2f317ff2a9d82a9b82f3320f0be6605e63efa6e98ff3cc5e441561be798f9187ac4141223dd0be66b9e71da217cce73cc24cc16660a5306a98582c12a60ccb3a4b9692b8cf30c1505a68234415e9ba79c170bd643b4f31e0d1fa5669e617fe17ff0fff85bfc2efe1735050b6c9e62c5a1f2305ff85ffc3ffec0790fd6821b418da0bdd067182b8c3d4e0da70feb830dc151e1e9f0f6f87efc2dfe177f050b8214c14922fa90f0385eac175690790f67b168412ee27091af8641e6ab8e09775b14834fb80f317ff0fffbf6e43ecabca17ddc833fc17ae088f054f82b7c177e0817755c9c6bcae6a17890fc4a2fc3f7730bff0fff8292418929ce10b338359c2dce09e70bf38585c3c2e09470ef382834140aa9f0fedcf8c65b172eab9425cb72e58572085344dcb96e42fee1e1f6a988253bcb731fff5cdcba6e416aed1b90af36e6e63ffe0c9768dc82d9bd373d5317a1885a5da37189b98b878237daa620ccee8dce6ae41802162d725c833943c4e09570ffb8287c3ebe09df0fef82a04175a17ad05a78797d0d72ccb96ca8884b575a186b9e3f487835b7220d5eed5cc3574b6959ab9f15caaae3d573bef14e5c6aae70972dcb9615caa74410a6c5a105a7b92e3c57308f762d087cdb85730c010b4087a05aa6209c6ee5cc2ffd59719cb98bff8223dd831acb984c7b606399731e0d06af830141aba82e14a5cd2a5c4b2de4b9d2f48283daa62174ec25cc58b414da166d5a98762e61802162d05ff85ffc3ffe0d694eec833943cda1e2706938255c16ae1ff7050f8787c3ebe08df056f8277c3bbe1fdf041f82a042f5a15e70429bf76507b21f210f2fa98e43f3aa139719c85bbc3bf23e9d699cae4e50da1d3399c9cae4e592a1e339fc9c82dc4168a1e9104f085bac3dd609eb0af585eac10d60a6b0f358361c13b6161b049d822c411ca8fa11e767e4e7327209e0dc9cc783447e60d5ecc9cc5bac3dd615eb0bd5821ac3cd60d1b0b3d824ec11f6ec50d09cc7ebc3ff2b63904f085bac2f560d1b0ef8b25443c1a0d5f7b1cc7795a8a1b6398484a1b44741e1e0d06af698e7fbd21e0d04868357c3bcaf8390fd787fe4150635f10f91877f42bfa3ab50f1e826f413d215e9069487d244f0217ab06c3b90e4185e1719065e827842dc615eb04499a4f3c8730c45297388b6df7e27af4fc1cfc0e46be215fd1d5a827a45b82099b0f2c825a3e07335f10efe857f4756a09e90af485ea417924f8f63ec8e4e44f021ed10fe285eac2ec215db050391bf43d1208f91c3990b138fb30b450f48b4f6411ca163b0f1d821ac14d609db0b0d836e41af208b0e9ecc2de43cf208b106dc97e6c143583d9c98c85edbfbb31ef90f82a01242f6d9dd9a64b82ffc3ffe0c55704ca5265c73216670f338359c16ce16e70f738279c2fce1fe7060b8585c3c2e091704a38779de732cb99642c9462d71b21f9d0fae8cb3494960afb0b7d87bedd46217ab0435829ac2dd60c1b064d828ec3ff61e07040d822ec3d76097b0b8d82aed1c021df1042a8783456f60be70f188779519b2be291ef987f34638a82e10b04877e411ca0825057363367f1b209d10f8aa93642cfa1f4d051a69366dd663309066287823f1b3296506006e3661802162d0fffa0565d6b21e07068385eac14d61feb057d8586c3f36096d1a21827a42bd21669057391864105208410be48339c3d6208b10fb3827e4188a1e0d05f38374412120b71297399acbd6b31dfd0afea65642f5616eb05cd828ec16f61ffb04f4950dc2df61efb0435829ac1076171b0bc3ac4857d62471743d4825f4b15aeba9047287f3413121df10f1282de456f599598f3d82bec9e2e49cf2a1b85e6c3f36086b0535ba8c4100e1e3b3387605662c5a09ad5c2c85eac15f60a0706c3bd965d462e258fb2cc3004120e0d070b83821ac14d60d6b0bf58586c3f361deb04f4857a414520c2906c0827042d6208b116a38ee4bc4b31f23062a877f42bfa4f175890950dc3e7a677105be878342f361f9b0f898224c10d60a6b0fe6859ec3c7694b10f266e1662c5a0b9b0f03857a43fda1dfce42cc58b43e460bab0fd5831ac12d617ab0435829ac1ad60a3b05bd87fec3c0e097b0b0385e1c2bf632cd2aeb9e97c3bfa15fd33b899c3c135a0b7d0f898224c3f9a08e50b048889b97331fff5b148259be7331fff0f7c87c15b4e20966f1ccc58b43e460bff714c859b417fa0a030b018240c3ec608e30433824dc166e0b8f042f85f7c12fe1eff06d68258c3bfeb2990f9fad8a42eee1f050f9087834137e1de57b4c87e745b82d4510efc87fe4103e1f6f554c8364410520bb929258276bed33) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15f905fc85fbc16de09d106c883603cecb0d5d05ffa919416de0b05683282ffd1d8ae6650b5f87795a6ca0dc104fa9e22ba6cb0c016eb2af0042d626c6506c8827d4949623a4eeb2c306c1436161b0bd5821ac14d60d1b054d878ec17fe09f52525877c417e21e9105a2b399564f208e50b1a830547be6ce790b058782c4d920a530f2982d341116172b0fe987e2d7f421e092eaa85abb9ccb0bff05ac85b6419b20d2f723285abbcccb162d0bc88360d84ca27090f588306c14361e1b048d85eac10d61e6b06b5826ec2f760bfb04c3a319384cb162d05d5859ac2f561e6b05dd877ec3d0e0dbb4632d1d3db0420a9d04ee857b4eae1e4658f1ab65e348cb0bff0561aa1942d7ebe45603c85d943cca8ec4d432c2ffc555e17ef0482b1a15a0cb17657f02ac9e3c0cb0bff0fff8599c1ace0b670b7387b9c13ce15e70bf387f9c182e0a170b0b8785c122e09470429a2e943df21e650f82ac9e4d9e616356768b3383974b1e130b7162e963ffe0ac3634282f9d1b4ac07914ae87b64180a1f670fff857d43bce0d5d4e20b3696952ead78c6d2c7c8c3ffe1635049a8779c101a1de573228a5742eceb12505b8b2295bd4a518b05d587eac2f56086b060d828ec16f6097b055882824181233dd0be677a9618021f230fff85ac418360a1b0b0d8786c8c8653230bd5821ac14d61e6b0fb382b9c17561fdb057d82a6c100e1e3b0fbd8341c10b61df91966857a5994a17cd7c5285a4418120d8104728324c5055cca58b1687c8c18aa330905268582411ca08930f7e87fb43d79f8a58fff87b343c12084505a2bd32419cdc8a58600b8495e64a87250bd587fac3cf60afb1966abc943d621e1b2991879ac10b633fcd792c30256b0a1f9b042d829ac3cd61e3b0fbd8786d7cf208e4c392c7ffc18360b9b0f589b1956b0a0ce70fce87fe5a8a1f3258b1687c8c17561fab0635825ac2f56086b0535835ac18360b9b051d82dec3c0e083b0bc3857ec3d6232cd05048302413d217cd04728324c16f21e250b71821a42cb2096d0f9e87bf3624bc2250528a8495c24b0dc16de2684976c4a1df1068d85c6c2f560a6b060d82e6c18d61efb0f588cb356b09b6258b9187ffc121266b33009956ec15ce1f4b0665877e4182a174305298354c7efa1e2b045583534fece16630b8185f0b844ba8250b588306c1436161b0f0d9190c2f56086b0535879ac17560d1b057d8281c100e1e3b0fbd8341c10b632cd04f4befe42bd1a8258fff83704a316172105d5831ac2f560a6b05f58306c14f60b7b0b8d85e1c15621df10628b1f15a0c20ae70efcb7404c526160b1f43956eb8f8b1f23476885d14484217ccede2c7ffc2c62bec50b1a824d43bce080d0ef2b991452ba176728c582eac3f560c6b0bd5821ac14d61edb051d829ec16f6097b0b8d85e1df38a1df1064482a255cf208e4fce2c7ffc16e291c50efc87fe415ce0ce705a2823951f4208253eda64717838a55bb417085e53838b1f4b05298582dba01bec5e03c8a574180a1fff0ef382035b5718ec585ffb95e42bfe0ba7051b87a3c173e15df053f859fc15fec6850b5fa7a1417a29e4506328a5742db20cd90602834bc2d5ebe45466283704167e080d0ef2835753882fda10bca63317fa8ab3450528a631417560c6b0bd5829ac18360b7b0b8dad384105998c58600a3d143be20d1b0bd58306c3d621e1126d082ffc1b220b6f05419ce3c2be61e530afa82cfc3c160d5d60a263d1618020bff0b6887b4415120d810bf7820b42bea1ec50ba187decfe6e0a6b05418586c16de0d910f586cd162d620c1b0b0d85eac14d60d1b0fbd899fbfa8b1f2305ff82dc5028a17ab05d5833ac2bb6f1450b588586db3220a6b0fbd830b4105a33090b89857d4db9a0af90bf782cfc1abab3a8f8a2c3005c28ad991056085b83c28b0c014a3087ac3828bddc156bc6051618360b7b13f16f916901a080d53226791617feb2790b1a834d4901a080d0ef2b1914139ee6458602a99161ababa78e322c30042c5a0d690f90a1e1416e2dc4505d585eac18360b9b051d87ac42d620c090b4882394158248a5052cbfc13b88b0c010b16b9e1418360a1b0f0d85eac10d61e6b067582bec3ed6085b4c22827a42bd22e815bc2661161802162d0fce9334c3bda16e91740b7e13a08b0c010b16bbe143f3a4cd30ef685ba41382df8586c085a447ff9ef858600858b413d215e904e0ade161b020a292d5e85b83cf0b0c010f58a51842d6187858600858b417fee48562c2877c41a3617ab060d82e6c3d6216b15ac287e7499a61ded0b74827041b020d9105b787fe505c216950bca85854ffc5b5858600827a42bd209c10420836038b0b0bff048499acc3f3a55bb0fa58332c14a60d530bc582ccc4d923f6705b7afa143c361e6b042d97ccc2bd1be858b5882a24ec259e8585ff835dd4da20a050606835a413b2cf88eb42c2ffc3ffe163772bc8799b8d0b0bff7702b95e42bfe0ba7051b87a3c173e15df053f82bfdb90a0d775368828141ad209d94024ac9e4141a480cee42e84141ad209d90f909571c2c6a0d352406af415310ae48585d5831ac2f560a6b060d85c6c639e16b0cc42c30042c5aef055cbc87ac42d620bf5068d82e442f560d8105cd82705fe0b09e90b7487e743bda4cd2f782c7c8c18360a1b0b0d8786c2f56086b0535879ac1a360d870bed878ec3ef6085b0ef8824243d1217cd042685b8c2c4a08e5618287e7417ea7b32e182c27a42bd25f333f596f4162c5a1f2305b88313413221eb1060d8286c2c3617ab0435829ac13761e7b0bdd8221c3c761f7b0be682b343cc60c930472822d4168ade51043a820741085a10585ff8273c180ade04ff02c58d59da2480cef02c2ffd5da20b3ef702c2ffc3ffe166706b385b9c13ce17e7060b8585c3c2e09474102b301526f2da0586ec8cb3564f21efb0afd823f419fa0a6b06b59060c2e36096b28c5ae5e3040b1fff04b3bc7c4140a0d6906eca48050091cc058fffb4de41bb2b2790b1a824d43bcef3f9060d8286c2c361e1b0bd5821ac14d6) (ReplayFast.packedGroup 6 0x15fb1966857a413d21f494bda877e43ff20ae72c198339b2f6b162d0fffba2545c8e55bb0fa58232c19960acb05298794c1aa6175304f98592c166616f31de0b1e5415ce1fd92c19829a55f2a0ce6cedac7ffdd12a9ab5172387e742cba55bb0fa58232c19960acb05298794c1aa617530b59827cc3c560aab0ff98592c166608ab0b798ef04fecec795057387f64a646d6b5067382a0c2f867eb706c685914f84e1ec9049c75ad61802e8950f4882d15606a08b104e8a32d410520d80cd5ac30043ffee8950efc87fe415ce0ce7299187a44168a08b104e88360410528cb50af485ba4659a0b7939e982beb196b179b0fcd821ac14d609db0f1dad583496b1fff744aa3f555e6a1df9057394c8c68ce1df104849fb8c3da255bb04e1822c43e960ccb0f088294c1aa6178b0599836d4171a3bc0d79ae3cd43f3a2e46c79ac7ffdd12aad350ef88346c68ce17ab057382e6cc52617432add8cd743e9608cb066582b2d8cf20a530f298354c2ea6178b0ff982ccc2de63bc11fb38339c2fb2b034d69ac30043ffee89504849fb8cab761f4b04658332c15960a530f298354c2ea609730bc5878ac3fe60b330f39822ac2de63bc13fb38fd9c19ce17d9581a82e6c2f361f9b042d85eac10d60a6b0f358336c2bb60d8704ed8291c3c760d070f0da30d5246a1ed10fe29f214116208e506c085ce42d821778c91ac5c8c3e461fff0573830e42e8617c3068185c0c137216630ba2b2e93186b0c010f91ba2543e92082905e483604aa9616d10f2282e84abd208b10f1e85ae415721efd0b0988c33606b0c010fffba2542bd209e92c19820a41a520ae706c085d0c3f5208790f628239b1fab162d0fffba25417560c6b04b585eac14d60d6b05cd8781c2e3615fb0ef88cb3412127ee30af4827a4ab761f490fa58332c14a60d5304b985e2c16661e731de08fd9c19ce0c2905e4825b4aa960d9d0f2282e84abd21e3d0f7e7e7561362162d05ff87ffdd12a15ff05d3828dc3d1e0b9f0bcf8577c2cfe0aff0b0b82cfc2d7e1f21060a877945bcaf6554caa9d3143f3a55bb0fa58232c19960acb05298794c1aa617530bc5878ac3fe60b33045585bccfecee8d505d5831ac12d617ab0535835ac1736171b0afd857a413d21df10694824241ae23f6705b785f64b0660c290bf7825b42e860869043c87b142d5de8d5d06a85eac1a36b3550ef88786c3cd6085b6daa857a341ab172305ffba254173615e904f4834a5b6aa1df10b8d829ac3df634430bf785d0c2f860a830b8185f642cc60dc5043c76d5613620bff744a82424be660d711fb382dbb66ab09b105ffba2541a360cdb0ef8824241ae23f6705b7bdbc417fee8950bcd821ac13b65f336caa822c43da20c390bf782ee42e860d030be176557d12aae54ccaac2ffdd12a1df90ffc85fbc16dece552c1982e6c10b617ab0f3582eac1a361e1b0ef887b441162ae5586c8920639cabe8950fce98f4becab162d05ffba25417e292550efc87fe42fde0b6f0f4882d15a4aa58330fce9334c13da1ded63ec85ba3a4ab2e6b0bcd649561362162d05ffba254e98a1f9d0b2e956ec3e9608cb066582b2c14a61e5306a985d4c13e6178b0f158592c166608ab0b79835c4fece0b4d63ca85fbc3fb2d79505d5825ac2f560d6b05cd857ec2bd209e92c1987d2414d20b6f57cac25b4150609390fe483114aa95d795f44aa1e541836cef10f0d71e562e86c678c3cac2ffd9b2a17ab06c38591d272a0a510458878443d224927054182dbb272b1f2305ff8e3747efa0a433f5b85fbc3dc616e304128cac41525cd95860082ffdd12a0b9b0af4827a43e9297e5045882944138238dd1fbe836042d861fd9041485f2416de554b0622824e3232b0bff0fffba255f62a0d650bb28e40410a6b27906c382e1c2f0e08470aff82e9c146e1e8f04c782e7c2f3e15df053f859fc15fe16ff0b0b85eac10d60a6b06b5920341a6a176b060d82e6c15d60c6b0f7d8226d892a0bd1138482fd43d6216b16fb28273d6b0a1f9d2525b41143be1c49585ff835dda3e20a050506835a50091e8958bffadb9415bdc89585ff87ffd7e2aece5052483124c9e6166706b385b9c13cef8e4df8ac5ffc3ffe08ff067f8329c1bae1f0f064f8337c1b7e0817755c9403410920d696df27ec5617fe17ff0fffa8f9416fe177f0fbf823fc19fe0ca705538375c17ae1f0f04478327c153e0cdf056f836fc177e081724abbaae4a01ab27906b4858d4166aabe56df287c85622a1df90ffc877bc3cde601329918d19cd8ca1df0d88af3055c90a162d0f91b485418360a1b0b0d8786c8c8617ab0435829ac3cd60d1b057d85f6c3c760d07042d877c4659a15e904f492064be660a2904b685a241b3a08e50f7e8304c1589d2158f5885ac417eadc155ac282e6c2f560d1b18e7770562ffe1f9d6d02bd8e4197dcc1585b882fc5e02a1f9d2b9a833f415ba08fd057d857ecc01a41830bd5835ac3d620b9b04b5a5f942dd1f0158bffa9f942f560bab400a877bd802b0bf577f260056180253230f5885ac42d224490f7f2c26c4c526174377788cd741996c679174365f96180216911eee69f9618361eb10b5885a44181290e4edf2c5ffc2cee0a057cbc6af962ffe1ef90f82878141a0a16770ef7b9cc43cdda3e585ffb15e5ad0aece55b72a9b943df21e65593ca69e4c9e695e572bc859fde3c995e58fff8599c1ace16e704f38305c3c2e09470ef3a279412ced6f168f86279617a2e064f8f2c2ffdcaf2480d0aff82e9c146e1e8f04c782e7c2f3e15df057fbdb941aee1f0573b28273bedcbbf3153686db9617fe1fff0eefb95e42bcda6e585ff87ffd85ca166706b382d9c2dce1ee704f385f9c3fce0c17050b8585c3c2e094745d2a081385cb0bff72bc8263c2f3e16ff4c72bd393d9cb0bff0fff877fdcaf20916fa72c2ffc3ffed0e50b338359c2dce09e70bf3be3962c2e1e1704a3a081331cb0bff05e8b8195caf21dff04c78777da1cb0ac347626439618020b9b051d827a411ca0ac1052c92293becb0c0105ff835a5ceca))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xc374ef46e5a356d1a8e8d06b4b22554d198e8d8bffb5a1417adb68d8bffbb5d4111d968d8bffbb39419fda68d8bff82b0d0eea86f172bc82cd411fe0ca706eb87c3c193e0a9f066f836fc177e1e3f6df287c8417eae8954b7ab3fd56e1a1f9d0b7e95cd419fa0add0fae823f483060afb0b7d87bec13f6600d0bd5821ac14d61e6b0bb585a6c17360d5b05ed828ec15d6081b06cd8236c3bb616870b8d8796c2f0e16db0b7491535d12a0b7138566dc362ffee8956e868e40415fa0d870fc38211cdfa617ab0f35835ac3bde0b9b06ad8256c1136a80d5ffa877c43cdec0150522bd324c40a554aee86c3005d12afb15590694c8c68cee775450682dc4850a08b10560834341b02fe0d0af49c0641736179b0bd5821ac19d61f6b0b70831042f5217c50ff2823943e8ab60cff06c58b5d12a0a290be4ad83414d217a904b693864db99b60d8b16ba25413d20b9b0bd5833ac14b61f5b057d85b842fd2096d0be2829f41ab18a0d8ef887b45e819b20d8bff877bdd01a1e6f6a0682e6c10b617ab0f358346c3c360c7b5406877c41112f40d8458ba2547265d40d8af4827a5081a17ab0fddbe7d3081be895600a82915e9927c432aa57a037901aa80d85f8b0053901bbff505cd8216c2f561e6b068d8786c18f61df1068685e4560c1bff58600ba2542bd209e904148f7739feb162d0f9185ffc18aae89505d587eac18d6096b0bd5821ac14d60d6b05cd828ec3f761ffb0f03820ec2c0e17870afd8e404659afb150af4827a5e3ea1def7cfa879bc18520bc904b6821a41b3a1efd2c5687af411ca1e630b4487893f3eb1723060a98a4c2e860d0d2add8cd74196a84c8f8fac58b43e4617ff744a960cc14d217a90f37825b41ada1fed0fe487bf4aa960b7d0f098798c104a61d9298265bd62ffee8950efc87fe43bde1e6f29918d19d25ea0bab04b585eac1ad60b9b0afd8cb34b06592f5f44abc3d43f3a16fd2b9a833f415ba08fd057d85bec3df6600d0bd5821ac14d6176b0b4d82e6c1ab60bdb051d82bac103608db0f2d85e1c2dd236813e4291533e1ebe89537e9960cc7202179b0fcd821ac14d60a9b04ed878ed6eea0b450f48823943c128fa104586ddd7d12a1df13e4292063ceebe8950fdd90c8c18f5877585ff85ffc2bfe0ba7051b87a3c173e15df053f87dfc901a9195624a87bd546eb1e0d7aba70dd617fea6d154e88273c3c1ae6450b5f7b5d617fe1fff04c7b95e416cdf57585ff87ffc1ad2295d593c858d534f264f305e683734139a16d544ba8263c2e6a0b66c4bac7c8c3ffee8957ceaa1bc42e6a166706b385b9c3dce09e70ff38785c128e1de705f38779510ea0dc128c5824841662dd0105d587eac18d6096b0b0585eac10d60a6b06b58294c19360b9b06ad8781c15d608db0f2385c6c3cb617870afd87d2c659a55bb111f877e43ff20ae70673b21d43be2d0610fe2b03e42e8a0ae10bf485b8c2f521e7d06ac721d6168a1e08c43ac7ffdd12aa4b505f8a76d41756096b0bd5835ac1736) (ReplayFast.packedGroup 3 0xaff069782cfdd49b0c0506ae91cad9b498a4d85ffada3564f216354d3cb85e5971a1ef904b283595f62a1ef54c26baae5a3e2a9d13279878347e96480d72bc857fc174e0a370f4782e7c2bbe0aff61ba661362ffe968d06b487c15ff1a08ff06538375c3e1e0c9f066f836fd00921676ffc6c2ffcc9e6a78d2406b95e42bfe0ba7051b87a3c173e15df057fbdb941aeda78d8fffa5a342cce0d670b738279c3c2e094740248259b971b0bff0bff87ffd2d1a8e8d42c68599c1ace16e704f385f9c102e16170f0b8251df77291950f7ab9635040a968d4746a8dd3cb1bb68d68f8b69e553a1858d85ffa5a356d1a8e8d6f46baae5f77264f32406b95e5232a15ff05d3828dc3d1e0b9f0aef82bfc3dea)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x166706b385b9c13ce17e7060b8585c3c2e09470f6c87d9dd49a1de6c0a6c2ffd149a0b5905b285d9452ba49577d8a87bd5caf216d90aff82e9c146e1e8f05cf8577c14fe) (ReplayFast.packedGroup 0 0x2ffc3ffe8a4d05ac82d942eca295d7d8a87bd5029a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 2 ||| neg 32 ||| neg 38 ||| neg 39 ||| neg 43 ||| neg 60 ||| pos 70 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 2 ||| neg 32 ||| neg 38 ||| neg 39 ||| neg 43 ||| neg 60 ||| pos 70 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed313Bank.Shared0.bankLink m extraU0 extraU1 extraU2 extraU3)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 2 ||| neg 32 ||| neg 38 ||| neg 39 ||| neg 43 ||| neg 60 ||| pos 70 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107)) (b2 : f 2 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = true) (b43 : f 43 = true) (b60 : f 60 = true) (b70 : f 70 = false) (b71 : f 71 = true) (b77 : f 77 = true) (b96 : f 96 = true) (b100 : f 100 = false) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [4, 65, 77, 79, 87, 121, 140, 143, 155, 193, 200, 214] := by
    by_contra hno
    have : (pos 2 ||| neg 32 ||| neg 38 ||| neg 39 ||| neg 43 ||| neg 60 ||| pos 70 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 4 : Nat) ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 79 ||| 2 ^ 87 ||| 2 ^ 121 ||| 2 ^ 140 ||| 2 ^ 143 ||| 2 ^ 155 ||| 2 ^ 193 ||| 2 ^ 200 ||| 2 ^ 214).testBit k = false
      have h4 : (2 ^ 4 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h140 : (2 ^ 140 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h143 : (2 ^ 143 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h4, h65, h77, h79, h87, h121, h140, h143, h155, h193, h200, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 4/2=2 by decide, show 4%2=0 by decide] at ek; simp [b2] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 140/2=70 by decide, show 140%2=0 by decide] at ek; simp [b70] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

end Packed313Bank.L0Data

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
theorem Packed313Bank.L0Proof : Packed313Bank.R0.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed313Bank.L0Data.last (assign p) (Packed313Bank.L0Data.link m extraU0 extraU1 extraU2 extraU3)
  have b2 : assign p 2 = false := by
    rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, true, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : assign p 39 = true := by
    rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b70 : assign p 70 = false := by
    rw [show (70 : Nat) = CertH5.slot 5 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (5, false, false) (by decide)).mp ⟨i, (coord (q i) 5 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b71 : assign p 71 = true := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : assign p 100 = false := by
    rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed313Bank.L0Data.block (assign p) result b2 b32 b38 b39 b43 b60 b70 b71 b77 b96 b100 b107


namespace Packed313Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed313Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x60e020e8207400383fda0fed81fb06fb417da03ec1dedc1bd80bda19ed0ffe04f6c03d83dda0eed03760d76f05760176873b419d809da18ed823b003b43eda0f6c076dc1ff80ffa1bfd05fe01fec3bf81bfa05fd0cfe0db6f82db00db43ada0d6c056d0cb6c12d802da09fd0f360736e066c1a6d0536809b071b60c6c046d0436801b07eb783eb01eb4375a0bac03ad807f07bf43b5a0dac05adc3358135a01ad0f560756c0d58355a0aad01560e56fc1958095a08ad00560f9683bf606fc0f2d039686cb02cb701960e96834b40a58325b04960096878b435f80c5bc3458145a022d0e160616c0858105a002d0fe607e6e07cc1bcd057e80f3077360dcc05cd0ce6827300737c3d981d9a06cd017e0e7e82b360cfc02cd027e873303337026604668033431f83e9b07a603a686d3406983a9bc1a980a9a194d04a600a6c3c981c9a08fd03260d26e0a4c024d0e26831301136084c004d0fc683e301e37f0dc605c680e3401f83b1a0d8d816306634131a018c1e8dc1d180d1a0a8d0fbe07bec0518391a0c8d02460446f00460f8683c340e18361b058603be80c3436f83a1b834301434321a090c010d8783038340c1a1a0c0a0df05be0e06830340818101a000d87fd03fd40fea1bf40bf5c07e83bea0df502fa0cfac13e803ea1ef5077a037af0d7a057a80bd439e819eb027a0c7a823d401e83eeb80df075f41eea07741b7582dd00dd43aea0d740575f865d025d402ea0e74067506bec34e814ea02750e3a063ae04740875003a87ed03ed607b41bb505da80ed076d7836d016d4336a09b4057d806d07ad41d6a06b41ab5c1568056a1cb5065a025ac1168016a1f35079a039af86cd02cd4066a1d340d35029ac3268126a01350f1a071ae06340a35011a865f025f61c340c35021a820d000d7805f03f540faa1bd40bd580f5077541baa05d419d5c13a803aa1ed5076a036ac35a815aa02d50e6a066aff026a046a803543ea81eaa075586d502d543cfa0e7c067dc06a834fa1d5506aa02aac32a812aa01550f2a072af032a0d2a829f414a804ab0e2a062a8115404f838fb87e5031f408fa0f94079586e502e54072a1d940d95f02ca0cca8265403283d2a0e9581a506a54052a087c1c95c00f8192a0495044a0fdec01283e2a0f1507de038af0d8a058a80c543a281a2b028a0c8a8245402283c2b838501ef40c2a1a140a15808507054182a1bbc0415f8205000541fca1be40bbd01f2c3bc81bca05e50cf204f2e1ee40ee5037286b902b9602e41ce5067280ef076f781390639411ca00e41f6583d901d9436ca0b640365c3ac81aca05650cb204b2c02c83cca0e6503320d32f8299036f404ca1c6405bd0cdec18c808ca08650fd207d2e07a41ba505d280e9076960da405a50cd283a901a9786a902a94054a1ca40ca5812902294014a09bc1f25c1e481a4a05250c920492c02483c4a0e25031200defe1ebc0ebd0d12828901094104b001207e281f141788078b837101af4357a1ec40ec582af00af4397a06c41ac5e0cbc0ac50162812f022f600bc1cc50462803107d1703a20da2875140a88128b00a20f22839140c88348be0a4402450e22831101114008b0f9e0fc283e140f08170b80e1076141b0a0f3c0585866102614030a1e84073de0e8406850d9e82a100a160b3c1c8506428121022170042078281c143608160b01820e82834140a08320bf04820082878140c08340a0a05808107014180a04040805c00083ff2033d07fc03fcc3a781a7a053d05fc01fcf0efc06fc817e433f013f300fc0f7c83be435f015f380be073e419f204f818f9823e003e43ef20f780779f0dbc05bc80de43af01af20579865e025e4327a1e780e79c0cf034f20a79013c0e3cc18f0127a0479043c009ef003c0fdc878f40f70377305dc01dc876e403701c7b87ae018f4347a0a3c1ab982ae00ae439720cb804b9ff045c011e802e43e701e721b39870f030f4087a0338083dc3a700a721939049c009cc3c701c7206390d1c051cf011c0e1c830e408701073001c0fec83f640fb037b382f60276403b20ed806d986b602b6405b21cd8003df0fac07ac82d6406b03ab205598656005643cb20e580659c04b038b204590fcc07ccc0f301732039906cc02ccf0ccc04cc806643d301d33034c0fee83f743530153380a607264193204980899802607c641e32071807ddf86c602c6406321d1805190deec17b8123201190f0c070ce06181a19050c80860706603dc0c190eee81060206787fa03fa41bba07e81be982fa00fa43bd20de805e9c33d00bba09e90cee04eec03d03dd20ee903740d74f82ba00ba439d201dc04e90c74c3db81dba08e900740fb4e0f6807690db482da00da61d6801690f34839a019a7869a01b7435ba0c68046982b7021a400d21fa80fa9c0f5037520ba901d40ed4c1b500b5219a904d400d4fe1ea80ea9035486aa02aa405530e540654812a41150015387ca03ca40e521b280b2980ca034a40a5219280929e01281e290d14808a00b761c280c290214820a07377066e026e87f241f900f930de405e48237401b83ebbe0f5c03c90ee4837201724339304e400e481d741d900d9386b203d2436ba07480b4980d202d741a9205481e49e0e48035d0d24829200926044800490fc483e20757706ae02ae8657407103b1304ae04c4805743cb81cbbf074403448197434b814ba025d82a200a2439120c880489c111001121f0907840384c3610161203090e2e0e84f0684028486424121002130f04070486824141004138302010243fe20ff01bf182fc00fc43be20df00c5df022e02f8867c413e003e21ef183bc01bc435e20af002f1c39e019e204f10c780478c01e03ee20f7103b80db8f05b801b8875c41ae00ae30cb804b8805c43ce01ce3819c069c410ba0a700271871c031c408e208700071fe1fb00fb103d8801706ec4176301d806d8816c433601363806c07e743d620eb00f9d81ac06ac415621cb00cb1e079c1b9d045882e7002c61f3007310698864c024c700980f1880e740c60346305180118870c418600863e083000310fe883f401f4437a305e801e8877441ba00ba38674007443da21d9c0d9d81b406b4415a202d01cd1e04d008d10fa883d401d460b5003510ea88354015470ca802ce866741338033b04a800a8879441ca00ca3f0d2805288094438a03d3a0c5183a70114410a200500f91c0d38353a07910dc805c8c07203b220d9102c80cc8f04c800c887a443520152301480e488324409201123802407c441e220a9c1b1182c400c443a220d100511f0c880488804443c201c220611868402844053a1c9c0211c38201822041104080008c3fc01fc207e1064e0df0f024e05f080f843bc01bc302f00cf0827843dc01dc382270027435c20ae002e187380338409c218e008e1fc01c03ec20f6103b00db082d8603600d6102b08258005870f3007308198434c014c301300e30811843e3810c3c00c03f420fa103d00dd0c174007421da106d002d0e19a009a100d083c707a8606a01aa1055080a807287c1940094208a100500f9083c8607201b21059080c8074870690029086484124002430f1007108688414400443c38401842042104100010c3f801f8207c10de005e0e03c01dc106e081700670609c001c10f6083b001b07e1ac00ac1038e873001304363b0460058e80c743e801e8381d006d0416821d1c0d1d814706504128201401e41e06401a4105208090064761c40091d008e8310011070420002087e041f000f0305c001c0876041b000b03e1980098100c087a003a043c3b03400d4082a041c38050381870320409021f000f0181c006c04160203001d01e0d0005010c8082400687601000a1d0f008380018070d00050080804380018030200010e8707410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc2114b4c23442c613169840085d441b1216311b34c308411012669840085d3453e209950610822042fc60a13068987f8c2c260b13054585e2c121627309bd4c2ffc190a0b3f06708a72412a238c904b78c12417a226a91af04a6a6180616030fe1830b42f1616130b0549aa6798228a89d54c5d341b16178b0ff18584c1a16160b061687b7412d928a9860087d3410aa0a4b05f58286c3f360a5b051d821042fc21f9505c8820ac1856094b05a585b2c3f5608ab0bb5836c478521de9141487db4123a09ac9e14c7d3413d20b1d04a085db4135928298fa6877a43eda162904d6878e43c3a0d1d047c82354174a3dc98b26878225b930c01182485fa42f8217d094e4c5f8418021fcb06158592c16960a4b0b55822ac3be20ab105c88b3263ec208409a64c29a44993086906924e32617f2090310c44c32617fe20c9867082cfa7e933cc1060087d3414960a3b0bf0820ac1856094b05a5824ac1156176b04d882ac43fd217e904fa8790410821e510f34878a4135922498f6882202789327810b2585aac3be2179115444a1263b8208409824cfa2418021f4d05e889e042c960a4b051d821042fc20c2b05a585dac3fd217e904948c6262cd209ac90c4cb2242ce93e899e6085aac7a121df105c88aa26156232898bf0822ac16960c2a9644c5d342be62bf1060985e74133a0a0b06164fc2617fe3b090fec830e43f1d3b0985ff87ffc14ce083904934f42618020a4b0420829a477a1390995f88a7c42cea1e950ba885f944411360986a1832f42ec60a4d1e608276a4413174d04a187ffc53e20d9515f8859d43f6a0ad106de877543c421f730ff18224a57e309f30af987f8c18260a8b05c58e7442dc6098294f8c5d3412860bb3043987f8c12260c0b06c587a2c73a217431d984f3c61a860abd065e85d8c149a382104ed8776c3e46164b066582e8c11361f1b0fb2823641a493d718458895c25ae31e83048987a2a4ae317e10fe5820ac2c96094b0b5587eac3c121df09338c304c2d153a7185be830b254e317e1060087f2c18560a2b0b2582d2c3e960d2b0b55822ac10761df105a682824562216b095d8c58641b3133b18bf088ec61a8608550fe5820ac1456164b04a587d2c2d5609db0b5d85a6c3be20a4d041185d8c11c608bd0fb2833142fb924b185ed892843be128b18fa68597412ba09ac9f98c7d344b220d429b98c8f443bd127319ce88ecc62dc6098306c18580c7a63167d06164b4c63e4635318aee826b24a630d430bf0828ac3e96169b041d82534151a16091d18c7c8c54631f630fb24c8c63e9a0d4306428af4415da3b8104d685fa4187a176b0f9182d2c1b461fdb04a64ef4647a217e895e8c32143fd223d1998885daa7ba30a8b16e8c7f8c2fc6088092e8cf2443e9939d18ba68250c6da21fc30f5e826f43d0536d185718300c13053ad1996885f8255a30b4b04554cb4618021f4d06a1821543f96082b0615828ac2c96094b05a587d2c1a5616ab047582fac3df6166b04f58206c2d761e7b045585a6c10761df104a68582414120a8d0fb282ac43e461f63049285894117a16190be8824e41ada0c8104d685f742bfa165d06cc87ae41651339184ce85e7418593d918b51823b42fb935919148821024b232e9104d685c74187a0c430b5187c8a5d231f4d06a1823b42bba0c4304b187c8a452315c105584f2463cba0a5d04d64d24611620c090fb24e24648420a329448c30042b8217d1042082cac12961e4a9388c33b42eda0abc9588c57042fa1331185a5830ac2fc13d118ef88210413560b4b06a54e44648220d4c9488c304c122615f306798775410e936118ff1828ca4c2309f504c64e84614761e3b0b2582d2c17b620a104a64d046144208809208ce20410753811845e832f41ada17dc9008c2204185a2fe1868982c4c121527e18bdd829ec2c960ccb0525858ac5bc338a10bf04d78677821df092f0c592c3df539e184908e28414961e4b06a58592c12960b4b044d85b6c17960dbb0afd8b3863e9a0d4304a68353413ea0cb116b087c8c41420da30bd182af4117a1f650f0e8789416792d6186a1821541046098d0fb8858243eca09250ef04b9863e9a0d43055e822f43c3a1fdd0fb1824f4135a1f650b67825744d4128618fa68350c10aa098d04118368c157a08bd0f0e8f682674316d90b2c48e86135208809ed0c5aac13761df1047082cf273430bb1050f85efc2ee121a18fa68350c19ba0add045e49a8652421ed905874aa8617620bff048f831fc2ee12ca184468e70269430c8d05a6492862c9616aa9c50c3004124217210420482861a8609ab0afd885026e430b4d055e832f456430da30bb187c8a46431fdd18e04f48614f60ccb0b1585f824a4308e30fb24e486139208989490c7be41a0a1f050642836bc145e0b0f048185df418ba08a90f418316468430a8b1210c7f8c3c65382184fd8252c2bb61e8905264ff061a862fc18f918df062fc234810f7d4ef06798216aa95e0c26ac2bf639c091e0c220416260d1296e0c350c2d561efb1ce0c77c4189a1f2298e0c5b74117921c18bdd8fb062c9616ab1b60c7a243be126c185d887ffc114e0ba70bb848b0614763cc18b2589e0259830bb10ba6883042ee20bbf0b3f830b24183174d060f82c7c185937418fa688d04192a0a3d068e832f2468308550fca8b9046a830d4304a6823543c7a0ce110a0c7c8c151a1df09720c350c3f1a084d0f91877c42d8a0a8d05a687cc43c11344185d885c7c3cfe17709420c2ec43dde0a3f0bb84fe061762176f05cf85dc24f031fcb0bf04ee0618021f4d0525828ec5d020841049485f84135a162b0f8e8332c14f60cbc9740c770418013681860087d3414d216690420826b4790308cb0665834ea6903164b0fe5492062d3638818fa5828ac2fc13081840082ec417fe091f06af831fc760308810bb88284c4603161304a94f406176217ff0ff7856fc2ee1390186a182ffc2ffe22010bbf87dfc19fe081f0edf87b8c2bc61f229100c350c17fe09e30ef182f8c3bfe0d1f053f85bfc3e45) (ReplayFast.packedGroup 6 0x3421042c49836532a1dd29d06c7f8c18260d8b0b458e742781b0a21068a82652681b17e3050987f8c2c260a8b0bc58e7427feb1fff1b92827d42bea0be311fa85f843ccd23f5860087d343ffe08551c5285f84104e1627045382a9c3d4e0ba704338599c1b4e17e51eda8c2942c960a4b0ee582fac14360d1b05cd87e6c14b60d7b0f7d8201c3f2a31750f1e82354178215e1064a82494113a0ce298bac30041a861f230b6282a34129a1fdb061d82d2c199608ab0f4d82ac43eca0b910bc8821043c7237b505e0823526f6b0c01069e828f41a4a1f030ee082be27b6b0c0106a187ffc2c9a1f8d1dea828ec2c761e3b049d834ec2c96094b05a587d2c1996172b0535835ac3dd6089b0bdd8586c16360b7b0575857ec2fd608cb055887c8c2e220b91060485e44692208410b93878e42efa08050faa8f0d26c6b09150b01858743d06170b111ac7f8c15153c358fa687ffc197a08bd0f4e835b417ba172913ea8249c69921de893eac2da47f493bd58fa68350c3ffe34e51baa8249c18ba0a05146a8592c3df61f230b62885543eca0a9b05a5822ac15621f55065e822f41ada31950af6826b251ab172b044d82ac4181221551a484dd563e9a0d43145882af4197a0a3d04d68577415da1f230ff487bec62ab164b06b54855618021f4d06a187ffc124e0c5d05028e2544d2a1f2319ca828f4135a15dd055e82db43f4617fb0ffd8592c12960a4b0f958d252672b1f4d065e822f41ada09ad0af68c6546bc929958609858ca632b1fff0b8885e442e4e177d1c0a49a5618021efb0afd8592c1696172b06a58d25615620b9104204e25618021f4d06a187ffc10aa0c8119f28592c2e560a6b0f7582aec156217110bc885c9c2efa1f55065e822f41ada09ad0594857b43dc238150f9185f743bf60d991a0ac7d2c2dd616189c0ac7ffc11460bdd0693859143d923aa9065c8e74457cb26710f994cf9617d60a1b068d8c7946bcb0ab10f958252c53cb1fab0f044c7963e9a17910f1c87d54197a08bd06b6826b4163a091d057c87b841a4934e586008350c3ffe17bb0fdd821ec18f6164b04a582d2c3e960a4b047582fac14360d1b06bd87bec2cd609eb045585dac2d361f23055885b142e220b910bc88d244108217270f1c85df4100a3ca50493831747f4b1ee1060087d343ffe1619069282ee43b820af90ffe87c0c3d060a2d054585a2c16521fe30609836641a661f330693858e42c8a08b89e52ca2c42fd229e91264492963ffe09a69c52c7ffc2fc209a69852c5cac17b60ab10504825326e4b17ff0fff85f843f4d2b2592e882af47e620cbc9e92cef043be228790bf08c89418021fcb06158592c16960a4b04558210417220db09912c5704180122258fb8832245f892c258fa68350c157a3385065e4a0961a86085506a68b41412992fc585ff883241a8608551da282f8c4f02287904fa8592c540a29c49ce2c7d2c2d3529c58f44833842fc2082b0515858ac12961f4b066587b6c10760a7b1fa24b3163e5608ab04a582d2c3db61fdb043d8fd1650c2094c97a2c21541056340505154ed162ffe177f1e60830043e9a0d430525828ec3df639010bf0820ac18560a2b0b158252c16961f4b06658246c11560adb0b4d829ec156209b11f4282af4197a0b610b44821043eca085119c2c2e8c3e461ec5061e877741359258586a1826242ec61f6505d187c8a7d0b25d10600877d418a238b89d42c7c8c17ba1fa29942c242c18592285840082ecc18e61fe3058985f8c3fa6088105108fc1619520ae89782c2ffc2ffe3ff90fb88f41443f133058fe5891e46cf13d0586448d4125a0b17a313084d4161a86085513c08592c14761efb1c808a1e413ea30c910028a816144621a10fdd831ec4382340584a587d2c3db6083b1802c26341299200594588fd227ff33d21157c88b0453f23cc119fc4afe613ea1e5099fcc2ffc3df6390112fc8a724167d25f990d08a72460f129f985ff85ffc43f3177f0fbf89e042c961efb1c808b9e255f30bff0bff8df04720238f90bbf8b9e43efd38f985ff885e42dfe3bc10ef885f843f960c2b0b2582d2c1a56176b16e48300417fe0b3f0ae08a2a42fa1317985d5877c242f30be310d08b9e62fc236798fe5830ac74f3164b05a5828ec2ed633989e3cc5e8c12992c7986d8828241699247992f08e40270f316e30fe14a1e6651209b0983cc2f8c516230491e7882af4197a27810b2587bec646123b986a182e441b6209f51b5c832f44a6217630b2687c8c2d8a25709b5cc7d341a8632d10b26895c42d8a1f230fc685d8c617223b09c5cc2d84108128b9865e8c2e61ada08bc905cc30043e9a0d430bff82154673216bd0fde831f4178e09570b8f858b418460cff102c87a7441b208411a1c87dc444720ab106288e162447309510ee88e32416dd343984a1821543be20b9106d882ac413ea09510be883054137e09410bf285b2413d20c290b14823e4159e09af05d285914100a177d0f0488624121a0c030b018eaa43f8616e304ee8360c1546168b06098312a41b322590ef882fc45ab20b6f1c648956412a209bf04fa826c25ab30bd1053482be24ab30bf904818e32412a216d11e248d104135e16530bbe8a9663fc60a8b0f414896610aa1f710ae8826c413ea385984c682534109a1f3e902cc300410aa17e90ff482af42fba0c2914244ce66516217e91dc087fa25b330801060082ffc2ffe15ff0eff8271c2b8e0a570b2b85fdc123e0d1f05af831fc14fe16ff0fbf87e3c55d21fe50bf285afc5832088106a08b864126e0c8504fa85f843f960c2b0b2582d2c149608ab0420831441b613e19956887f6a5c33174d0b02823444312160306168282c52221e0a960cc5d3410261e1306898304c12260b130af9833cc12161dd506168580c3f6933e98fe5830ac2c960b4b0525828ec2ed629e9860087d342fd21fe90b34829a4135a092904204aba61002174d05ff8dea4126e1605133485e74133a0c2d06058582c12161fe30b0982c4c2f26095306898c5a455420b8912b4c220472d3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39139ba082cba522717ff157182dfc3e8e0d97057b87fbc103e15bf0b378577c3be20c5d048482ec42ffe1661106682f3c3db208a90ae282ba42ba61fe30b29820cc3c661771042c820643c320c6114c64c78e3e9a0bdd0fd1822f4157a0b6d0f0e826b255c720e306a64cb8e10020bb10408858443ce2089704ba89bb42efa09349071c350c6d820c450b788588c3c46336295b1c7f94185933638fa682154149a1f55065e822f472c70d6d0bee82ca41b312163860085ffc3ffe08270b138229c194e0aa705d387e9c10ce0c670b338281c124e1f270b9387a9c18ba29230b258292c2d5608eb0420877c4148209091291835342fb6083b0b308252c3e9609eb063d8ca8c13c224a49951c7ffc2c320b2706cc87b64115215c5069382ba42c8a1ec90ae98774c3fc60c130b29878cc2c6626c10f2c83184611925238fff8e48e109a09a69491c2f6c1a9a0d8d048185dd459123343068a8e172544717ff0fff8b90c3d0a17870ff385edc11de17ef040f8587c3e3e0ca70b87858bc175e29431ee188f0e18ba16ee9ee1c830c2ddd2dc3847682db4157925c38fa687774157a1f6d05cc4870e2d8231fd0ae94bb0e17fe0a2105748574c3fc617130f19832cc3e1616c10f2c829e4162a0a03041e4830e1206177516448e4f45a86334306c68e4426687167514c185b447a792d43840083454110125438bbe85f94773929438f3a827d42dde27830ef74b90e1a860bff0bff82154570616ff051185dfc43421fbb063d8870412961f4b0f6d820ec1a9a261104a649e0e18ba3b838bf28a47257071fff16418e0b43ccd3d8385ed8592c2d56253d0ef84e60e4602160a94c1cafc43f6a1dd50fb9823cc3fc61613054585e2c3d06097d1ce84f20e19c21f3e9641c5ffc3ffe39fd04138589c114e0aa705d387e9c10ce0a07049385c9c3d4e0c5d16814f40e15121df09681c93f41a861fff0bba8a934134e20030ef885aac1756164b066582f6c17f60d4d05a687e343e4608a304468369c2fca389c9001c7ffc1212084d06a682f6c3fb6164b05a5822ac2d622f2d06288f4f41b4d39fd86008e3f45f7931fd8ff185c4a43fb3a2d0fe14fbf6100209d90f64823a42d520881143e85f8c3dba096d0ff18342a49fb0c011c7ec32243be21eab04a582cac56212f7d840082ec410220a110b088225c2dce17e5067a85df42c8a1e35045c87bcc162608b29f3ec5d3412861ebd04de82ef4199e1ebf0b2287b2419ea1f3915f287a0a70fb0b1506164a1f61002174d0b5487aa440212fbd9d5e879d46a7a17ff1af089e042c960a4b06ba886f4197d25bd8fa6832f4157a163d1a98486f618020b61042083144651216b09d5ec5ffc447a0b0705db85ddc15ee1ef70b9b87adc417a0c5d0b3b482f64f02164b0b55877c41212253d04fa859dc16ee3d3d8bbe85f947fd9353d9af0894f63d1239109c9ec5f8c555a09430bf18284c3fc61613054585e2c3f86323d85718260a447b27dd161e4f0f619c21df0961ecbf746bc1343d85a5878ea487b0cbd1c1ec2af4507b0bdd0eee880f63e460c3d04d64bf762ffe37dd8670878fa4fbb339d13c08592c149616ab0ef889874121231dd05c7831743bbd31dd85d885d3456ba0c5d0bce82674121e084f06438339c161e1e8f0f8785a3c185a17e506058582c3fc6161305798254c6dda177095aec20042e9a086f0f238345c193e1fdf06478238412061f9d06ce8273c185a08a90ae28282c12160c13058982acc1a262249053c4e17610020bb115f889ab411020c110b08831d24f3b088d16e04ee76439a1e8295cecca741285339d84a189e042c960a4b0b55877c41212261d140e8d8742fca1661047083384663a289d194ec2e1c2fce176f066182c3c145e389d8bbe88f32513b209d0bbe82cba413b09431ef68f874152e0b9f046188f343d1d331d8ba682f34198e179705c7879bc195e291d90e68240c2efa1e829f0ec2cbc2efa3fec9b0ec3384187d261d8600827d43d120d4d05b087f6c10820b4b0628822ac2d61281d8b55877c419c20ade9ff6c2004176234ad13768dbb42ee208110b08834d27bdb080105d887e84190e0d870f438240c2b8a1ed904548b8326ddb0b0d127649bb615e616f30ff18304c1b16168b1f964b3b615c638789a76c592c149524ed8bbe82a44166928ed86a187ffc3f0a0845044f8329c2e1e0c8515b6c7d9466db089b1d3c82a6a7adb0da9053c4b5b668da164b044d85b6c17b617bb1e36877c413560bab05a58332c3c760bfb1136ca2c441193c6d8b44821344a59346d8b55828ec3df61df11458881b62d12084d104687eec18f6094b0fa587b6c2d36083b12964b6b62d5609ab0b2582d2c1ad60d4b0f1d8a2c453d12ead851287a244a5926ad8bf18d034555b1fe30b7182a2c13053cad94f88b2b6781a3e2c9a56c594c16a61fe3058982a2c3f163f2d9d168e7425e5b392d06004dcb62fc6340d0ff185b8c3cfa232d85458360a7a5b089b0b6d82f6c4a5b28250fb24e4b6149616ab042085b843be13e2d8400887341102340d1d16c5b8c3cfa0d829916c20042efa21cd06c185b8c681a08809c16c7cfc19c235e09816c7d541979202d840085d343dca17af0b1a8240c2de626710f4148f36100221cd0f418240c1b5e0a6f1a068a7c4519921cd840082a2c3d161fe3048985f8c10e628cc9966c20042ba61fd30ff182c4c2fc60c731466cf034110130cd86428bc12419b0c01047085d847a21374d8fb8833c47fea1ef9068287c14190a17e115264d5362c26254d84a985dc2729b17ff04fa8577a629b1f4d06a182154149a08230bb18e042749b1fe30b294a936100217ff0fff8209c2c4e08a7055382e9c3f4e0867050387c9c2e4e092704fa8369c3d4e17e50bbe83174120629f10f418f0347ba1298d8bff85d3c179e166f0b22827643d9215c50454823a42ba61dd30ff18304c3c6616330f2c8c23646421e989046c7d341a860abd065e828f43c7a2d309586c5d34128608dd055f879bc3e9e17cf0bbe8240c115209d90ae28b8363d06) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x177d06da832fa7e8f174d0501829e415061ea91d384ad1e3e9a0d43042a8208c3ec60925065e822f42c32396298a3c250c1a8617ff052285b14198a1f230ba78218c13b21ec90b748574c3ba617d30ff18304c12260d8b06c987ccc3d161fc30b71825f41b060cb9067a87a426b0f17ff0432834142d0a17310b37831743c1217ff1869832fc2d1a0bd5124548a1e7c0e24fb0bae8215c2c3e1fbf15ad8c4ec124238a105258792c1a96164b04a582d2c2f560bdb0bdd85e6c2cb609ab042d857ec6e82093e9f03c350c3d3a2ffb0af887e14108a0c170f0f833c456b62807065088f0c2e1d2807947682da45a963ffb86828a88a5ff70d4317758350c65f62b5b189d8328471420a4b06a58592c16960bdb0bdd83534169a21a1065e8f4ec2ec61f7110504cbee56360d39171583174162d34fb95658350a49f70c01151d8deec3c220911068887bc413e20c570f4082bc417ce0d050f5885cac1156164b05a58772c14361efb054d87f6c10f60d4d05a6891ec1a860cf90fb28358c2f461f22923dc350c11c60c250f91877841b462fbb8faa822f26f770d4315ad894ec6b761f85042282ebc1a0a3e4a9addcc4ec194209211c508292c3c960d4b0b258252c169617ab044d85b6c17b617bb05e585e6c2cb609ab042d857ec169a21a11ba08f4ec3ee20c8d10508b5841a0a0c6e9e9dcfa6c10ca0d051069494ee1a86160d1e6982d32627730cd131d8f34c5ad60d0510cd498ee7d360d0517214a8ee177231db0f0b823bc2f3e1e5f15ad8adac124238a105258792c1a96164b04a582d2c2f560bdb0bdd85e6c2cb609ab042d857ec6e82169e98edcb7ac56362b5b0f9782abc2c5e2b6b04908e28414961e4b06a58592c12960b4b0bd582f6c2f76179b0b2d826ac10b615fb1c894ad6e1a8608550f828f34c1a9a0b4d0f068e16c19e216231af58226c19360a9b0b258252c16960a4b0f6d822ac7142098d0528836c270b70d431f4d8f34c3e8a0d4d05a682a34433638a105258352c2c960b4b044d85eec2bf61f6510d08238c3e45219b99448b1e27d372c0b06a682d34653638a1154dcef0453d5329b86a18292c1a96164b05a58226c2f7609ab0afd886843be20c4d04c487c8c2f461f64958dc30041a861e110488834443de209f1062b82bc43bce1f050f5885cac3e5608ab0b258252c169609db0f7d8206c2d760a9b0fed821ec1a9a0b4d19f587c8c11c61f8d0fb285d14629933eb86a185e8c3d461eb896f5c34e463d535eb86a187e14108a1f6494f5c88943be131eb86a18320c69d62eeb8b0687834132e0b4d05ed8592c149638a11c884b3ae2b8208409a75c20042e9a2dab06a482d243ece17b70bbb827dc3fee356b15b5cc3345ad62c0b1805835325ad71f7115384d5ae12861fc106508e2842e6e167705258352c19d2164b05a58574c2fa60bdb04d5857ec3fc6091306a682d341b161e8b11d587dc4191a20a105bb8218c19ea21fc91d5c350c59423ff296d5cbb2c5c5621ab0f0f85c3c63570ca11476486ae56561f711e698a9c4194209211c5085e3c14961e4b06a58592c12960b4b0bd585eec2f36165b04d58216c2bf6374105474acae1a862c0b06a682d347c560ca11c508ffcc2f1e0d4b04468f52a7c5730cd18054b8ae18021e110f788315c3d0208f1057882b9c190a0ca11e90836c42e561f2b0455832ac2c96094b05a587d2c3b960a3b0f7d8246c15361f6b14588b094411a1f650bf485d643bc12ecb85b48d7cc6a960b1714654ab2e2e5608ab0b2582d2c3df61fdb043d8dc841a9928cb86a185bbc58160d4d05a682f7c5416088d18058e2841a963d4b85a58af025a9724810fb24d52e1a86264b0fc282114182e20d31f25c7d945c97089b1a6985a6a4c970d431f058ee2c58160d4d05a682234601638a105258352c2c960b4b0bdd826ac2bf621a11ce04ee2e18021f4d06a18784416220c5705408cc2c111a248b0b2587bec3e462b0b06a685f6c1076094b0fa58366c2eb61e7b063d8fc2a49171f4d04cd82d6c2f76167b1f85cdc2c5e172f330f5a4dc2e3e9a085513888585256171f8d0f8b4cc2e3e9a085505a685f6c12960d9b0bad85ad4156a16ed0b0a4f82e54161fe10f038c34c192d3a0b93998250a5417220b1605835324417280b05a68b02e17b6164b05258e2847b05280b9ff98c02e6bc20a8917de4ffce1a8608550fe08248471420a4b0b2585b6c131a17a314c94d7ce3ee208f106788f34c1a9a0b4d048685824191a283319718cbca55e70b4b10504cbce5ce638a118798352c158e0b4b105087e34128d30f384908e28414961e4b06a58592c12960b4b0bd585eec2f36165b04d58216c2bf621a11ba085dd477060c3e9739c7ffc54e20827055382e9c18ce166705038f2cc6566307306468c34c1b4d307384a18350c3ffe0b4d05ed85f6c1076164b04a587d2c14761efb0fd587fec18f61f2304518c78c1a4e3f3306d385df419ea17e51b994cace3ffe1f8d04d34f2ce3ffe0d4d0bed8252c3f5630d306d3832347e671f910f044bcce5b861dfc9b99cfbf44e6715d30be987f8c12260d8b0f458b4ce3f86353385718360a4a67080105d88a0cc3cea09f50f238345c3dbe16df04818dcb4695a177d0f4185dc415161dc50b68880ca50671fff13e987a9a40671fe30659829e42d52088093e9cf34c107e2a7104908e28417be0a4b0f258352c2c96094b05a585eac2f76179b0b2d826ac10b615fb1ba082b7a45a70c1305c54f34e17b6083b1a69c592c3e960a4b05158b78261a70cf51dc14834e17fe17ff0fff8a88c3f820cb10b988e94c1a3e1f7f05338e28414960d4b0b2582d2c17b609ab06a6877c4109a0b3e9d29c7d341a8617ff0fff821544b2617bd043e858b418460cff0f3385c8471420a4b0b258266c16b616db05ed85854169a1eb504c64964e18021ec114c9c5ffc42c617211c508292c3c960d4b0b258252c169617ab053587bac17b60abb0bdd85e6c2cb615db04d58216c2bf621a11e898363c2e1e23139b60835327a2717ff1489822bc2c5e) (ReplayFast.packedGroup 6 0x34bf199f82102697f080105c8822044ae217e3048687f8c1096340d04a285b8c12fa0aa2999fc30041902176105948aec26a7f303f1e9087d341a8617ff0bf087f2c1056164b04a587bec13d630570ba78e0f4587f1f4d0f0e85cf4135a1f6d142b4c0fe1a8617ff1c50832c43e620a4b06a58577c2c960b4b0bd58226c11b617bb0fbd857ec564a31470fb287d8c3e461e090b46877d255bf09d90f6489d5a45bf38a106a582d2c135637dd0ef84e37e1a82351f1baf8837e5ede38a112978352a6ebf0d430bff87dc417e22faf0aef8be7c7142172105258352c2c960b4b0bd5829ac3dd6089b055d85eec15d615fb1c808d85c117a0cb10f988c51c3c121f6506d18fe7e568e1f2297cfc30043e9a17ff042a89e042c960a4b0f7d88c7c1082390105c88d85c2fc231470415895c4129627e10b6587eac3db616bb045e85b741ada315705ee826b43d1a15ed0b9a825042d921e3f13ab87b6415c20bce918fc7bec72023d21065e4d47e2ffe1fdd15f782fc45f5e200f05d885d343e9a17ff0ae987f8c2ca61e33060585dc469ee09ad06d6830b413521e3f069e82f3c3db217c50f308796257df206f0ae987f8c1816170b1977878ec1a760b4b0665826ac2bf608cb0ef88e4047142336f11124cbbe2e9a1f4d0bff8a3bc185a0dad127b826b251df15ed04d48bdbc46de38a097b7cf3046edf16ab0f7d8a7ac7202336f86828ae0a46df17ff0f258352c2e96094b05a587d2c12d6161b04d585fac3be21e390aef82c542c3a1e3f0ffe8780c1a7a166f04b483414144a08f89037c5ffc401d3faf8f6c8fc125f5f0a3b069d8592c19961fcb04658b782475f08030fe14f6be2e9a17ff0fe88f43c7c5e1e450f8882e243c6217930fc98314c3fc60c13048985f8c1a660c0b0f9985f4c625e174f1c7b88a3c100208810ba68d4bc569e0c2d0ae4833a42e7216a90b1c4d4be3c76252f85a5826ac5fba1df09897c27643d9216e89f17c5d342ffe2cd71c7b8f35c2e9e3f0f15478e93c605e0c2d157b8ad3c761e0bce9817c20042e9a0bff0bff87ffc2b9216e9067485a94114a16a9046082b042c6217930fc98214c18a61fe306098584c12260d33054987ccc1ae60bf30bb9821cc2c720a610f9c823f410da0a6d0fbe826543e1a0ad50baa4ad3e3e9a17ff0af68abdc135209ad05e7833a43bba16c91f4787bac2f7608bd053287e62749f08010ba687d34531e0c2d0af6822041426161304a98f40412121df10b55826ac1756164b05a58332c2f761e3b05fd826b472021ddd045e4a63e2b9216e90f528da3a7d1f164b0b5588c3a6d1f080105be8f7441b052a8f8ba685ffc451f270f0616857246fee16e90f1d87b641696330f05e74fc3e1762160b16078f03a4e1f17ff1d7b4ec3e3c760b4b1987c26ac461f08e10ef84f43e2ffe0bf104248b35c2e9e0cc51c7b8c3dc43ee380e9707c36242ea216309307c7f8c18260d330f99858e42e713c0f967b82002581f3a370b09836244a99380f8bff8d7dc79ae200f9d6b82ba43db232d69bfbc7d342ffe0dad0ae4826b42dd2163d0f6c82f3a6bef1f4d1a7b8fbdc135a0dad117b487de576e22c09f7bc20045ba217ff0ae98ebde65ae2af78f6c82aa415d122f78400880442e992cf791e08242a69ef17ff127bc28f43c7d38f78bff8a3de13aa1e3e987bc30042ffe29771c8087bec2bf61dfb0b2582d2c3e961fcb0f758352c2dd63eb70bf04a5de2ffe2277116085f842c560ccb053d822f4197a3f370aef489de18022bb7135b832f42f761fbb0b258252c149608eb04f587b0410820a4111cb4aede180217ff051d878ec1a76164b05a58332c3dd60aeb04658fade3d82084105208ca5a4d6f0c010bff8577c7e6e08bd0fdd821ec12960b4b04f58572c50ae0a41118b4fcde2e9a1f4d0b6e835b4135a15ed12eb8f35c706e16a50f528e8dc185a0b7d0ae487f941b062e3784b685a2c18260b0a9d1bc302c2c161fe30b0985e4c12a6163106a88f402706f08010ba689d5c15d215c90460830b41816160b0ff18584c2f2609530b18836247a0125d7840085d342ffe1e3f057082f3c3db227570ae48804275af17ff06548cb5e179e0d3d0f1f4f35e632e0800966bc27643d9230570b748574c2fa61fe304898594c18a6351693abc5ba42e9a15d30ee987f8c18260c0b0585830b416fa1fe504b64c55e1a8617ff042a85d3c2fba09d90f648228c2d8a0da30b748e82c3c12177d0b28832fa50af0cc50fcc4c15e13b21ec91dcb4fe5e6cd2080097cbc350c4b7a2797849e87c8a772f08010b748b7442ba52397840085ffc552e174f04ec87b242dd231978ae985f4c3fc609130bf18594c18a62d16954bc5ffc652f0d991e8b85862792f09430b22827643d9216e90ae98774c3fc60c1306998362c3e6616390fe1825f43e7123178f6087a827a2f0ae10f1f4b45e110235179e808945e1aa2391786c4858c2522f1f93188bc304c3e6521178600834843e4208409b0bc7f44702d261785258352c1196164b05a58332c3ef615fb069d8ac92702f0c010fa685ffc19062ba70486828242c1227e117b38c3342fc20d8f0fe5820ac1856164b04a582d2c1a561e5b06cd85d6c3cf608ab0aef836c42d620d050b378c34c197e168d0be8832046e160bd517854bd9e1a8617ff0fe0832842e4238a106c78577c14960d4b0ba58592c16961f4b0bd5829ac3dd6089b055d82bac2bf60d5b1ac387d94568e1f230b46832fc2fca0cf50bbe8a7c44dda254304ca82ed42c692ba78bff8ca9c2c960a4b1c508c3341b1e17ff0aef8f4942ffe08650682859bc4ae21f911869832fa654f1fcb0bd5829ac3dd6089b04cd82d6c157617bb0bfd85f841762094306a185ffc3f820ca10b908e2841b1e15df1b858352c2e9608cb05a587d2c19960aeb0afd8356c1a7631471ac387d94568e09c50f918228c63c6174f0b22827643d9216e90ae98774c17a617d30ff18304c2c2609130b29834cc19660c0b06c587ccc2d661e8b1e8087f0c15c60da506848fd1c2c7217390f9c85c4414fa)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8bd06b699302f7230c0106a187ffc10aa0b9b0fcd8296c14761efb040387e5413c20b2722d087c9c5e5a0c8124c8823149521499186a187d941536169b0f4d82d2c3e960ccb056d833ec18f60c3b159283534129a75a12548c7c8c3c7a6461064a82352852378910fb28226c2d364c918b2587d2c14761efb063d889b2f12308c50ba293c442c960abb0bdd940443c7a0cbd045e82574c9814f11851d87bec5162208d043d82d2c5e5a176b0b1487fa2e6230d430fff85c9cb7c209273d088592c14761efb1458882343f76087b063d8252c16961f4b048d85dac2d36083b0bf487fa43eca094d0bd187b14b94263c0bd08c350c10aa0acb06b58786c113616db05ed85eec3eca0d4d04a685e8c131a1ec50b9a822d413c250110f1e85b84bfc1501186a187c8c6eaa7fe19a1e857eabfc30cbd045e8597412ba099904a0877a46d0241c0adf0c350c3ffe085505b485884e3c2164b044d85b6c17b61f6504a685e8c131a17d514f895584d3c3476104f082c9ae3c30c010fff82784164e45a10f938bcb419020c893fd055b86834230c905f185754187222250f44833843fae0a3f2c708b9e4151d5ce18bff8345411a22e190b6085e343e2616130405563862c427ba10bea97d843c4a0a250ae79168418dd5f61bf3082cbcaec2776184708573aaec329f12ab091d8680827b618bff834547f5e3c0d0ae985f4c3fca1fe304898b8642fe61e8b1b6885e32aac317e31a0687f8c2dc6097d11965a58610021fff04408258410260c130f495f9862cc208e10ae787b64450a17e1051587d2c2d361f650ba28353ce4c308010ba69e1843fca6c61295082202d8c30d151fd7832a411a221c2b230c5c0c187a6ac0bc30c20042e9a32cd2830521863dea4e2106a654186781a2af72a4088042ff431f4d0f3582fac14361e390fbc833e4193a0968bdd0c23842b9e45a10637828942fc20d4305158bd143e96169b041d99b02eb43088d05fa556862fca2cacb2d0c58848b4322ff3cd0c574c2fa61fe3048985f8c2ca60c53244050686140a16051f848c3242baa2225067087f5acd431efb0afd8592c16960d6b06a5878ec53d152a186898e4f4162616031942572862c520c290f62532863e9a0d43042a8292c14761efb33908790c15fa1efd047687c8ca0021fbb063d8252c3e961edb041d97d02ce430c0106a18215411f60cfb0b7d8252c16960ccb0f6d82a6c3fb60aab0fb28793413620db10bd18574459fe098cb490c5dc4171208910f185448610261e1306098244c2be60cf32b805388617b61fdb041d998862c960b4b0fa5828ec3df60cfb063d8ac92a4431df93f805888610023faf04405f0863fb60d4cae10c234411016c219be089e042c960a3b19cc85dac3ed60b4b0fa5821ec15f62b24a810c7f2c1856162b0b2582d2c19960a3b0f7d833ec14f62b24a3e0c26c47c320d4cade0c27643f916bc1b6808250c142664411c9e58f0614525980a1e0c8ebc18597dc1840085d34128608811e079810414260c2d0b098200cf08169c1988b85eca93831f4d06a18258c2e3a0b3ca0e0c300410820d692dc08792a9d8309290634826b2ad8339c50fb259b0678f21f64a360cf48415797ac1867e8360ab5833c0f06165ab061a861f2316e08338aa5836cc121a058b0612861f250b7192502b98316e311965b3062ffe177f0aea9dd02a98358c10f1f593061a86085505d185f72b18309d50bf05a30619c20d3ea460c5d34185a17c9060587f8c19a57f41a5a083002be83098d0f265bd063daa4a40a7a0cb7441465774185f18f4844341674185198908414b17b4186a1858343c1a094ca5a0c77043bc1734185ff857542fbd63418bff8577a868322c114585f50613a6093305d4879629a830bb104a1826142f0a17e7052785a6498820a32a4a0c79643f8622d30499585062e9a0c2d2320835f45c6d6e4185ff85ffc2efe28b10fbf5990612721eb8a320c5d34c4820c2cad20c2e943c116a419e90822f2948315d5059f5c9061b0616e33e2058906745a0d7d3e20c250c75522d32b620c2a2c98831fe30bf190102a883094b04fd59106140616133c20c5e2c3f855841855c82ac2d08317d1055852106180216290bc88d642c083393d2020c220410017f819c9e82202bf0309430bc98294c3fc60b1306058362c13165300adc0c252c12d56b8184a18302c2c161fe30b098334c14660953061985e2c2f923d010fe18318413ba5c80acc0c30043e9a0a4b051d821043cd209aca0c0c5d1410521f65044d82a6c2c960b4b052585dac422e1fe8ad40c5c3418c20aa30f3e826442f9208090b5287a62b9031e990b4c85b64183174818b01830b2a90309d904e485ba2890317ff045785fe4960168819a088200291030bb10b109fc042ee20b511c8b5fc0610020b890b1893c063ea20880bb80c7c443c6157018eea829d2ce030db104d887e4418a22eff0ef852c062ffe34ff045754c06da021fc2b180c27642dd20ae904e48a1f2da03174d0b718260c1b061e031e98514062e9a0bff0bff82714124a0bcf0f6c822a415d215d30ff1820cc3c660d33065987c2c10320a39062c821e43fda083cb900ce2843e0a17e111128ef0418561df105a585e4411560db0b200cad6c627544018bf09e00614820d98ac00c298416a968018b4e826b290030b4b04d55c0062c260a12a800c350c4ba2164304b187cf25fff0b2905cc4dffe1a860a4b06a58592c169617ab0afd878242d1a1f2292ffc7bac13d6164b04a58292c3e5636fe977fc5744108136ff9c50836c24dff0c010594829043c820db0917fc7b6411520ae8967fc3144108134ff8bff8f6bc146e0a491c7b8bdfa41ff16e304be8360a5eff38df106f87dc417e2297f1c8087bec2bf62d7f8b2582d2c1a9638a113c04a5fe6c2e2faf1a9f89f843e9a0d430bff832f4117a16dd06b68577c135a15ed156f85d3c198a0bdd18df8e2842e420cb105258352c2c960b4b053587bac11360abb0575857ec7f3e1f6498dfc30042fc21fcb04158592c12960a4b0475859ac13d6) (ReplayFast.packedGroup 6 0x95b0f1d82fec17aa1f23159287d54c6d30c0106a1822f42d460da30f6082d343d420bf506208590413695969860087d341a8640690b2587b2c2f561eeb055d85eec3d820ae10faa87a84117a0cbd0620835b43c120a8d0f91946a4682a1dfabe34c2ec4b0d22e0f0bb89d1a612a670013234c594c3fc615d33110561a62f260c530ff18244c2fc617d33110501a618020d4305258796c14761efb05ea87c8c151a772906008350c188216410f0487eac10d6094b05a58336c2fb61fbb047d87d6c169a2b250faa82fd4117a16a304da546a6180208550520836643eaa17dd045e53aa611360abb0bdd87d94198a1f553bc856aa6f5926bc8b554c2ffc3ffe7d29056c8fc2416d20a0505f08299c3bb217d905938349c72460c010fff930a43e4e1dd12b949bca42c961ecb0f6085a82de530c0105259dca63d820840ab94c30043ffe0c411142970a413ea0da73994c5f94f0c153298fa68350c10aa3d90be94dff2492521e890fff82fe4140a1f27049382894e85234ed1e96524a618021fff35e4821342d123d2d0b258292c13c20b273a148249c3db22f2d062088a1498521f270ee8970a413ea55a106d3570a61a9a3e190f58530a6a85222feba14d07241801542984a18574c2fa61fe304898302c1b161e8b368087f0c1406323cbfe4c5a24bd915fc985ff87ffc72020be30afd8299c126e0b4b06a58e282d7930d4305ff821543fae51c904c48929471420a4b0b2585b6c17b617bb06a68253413ea098d05118e784167d51c98fff97b24134d41c985908228410815ec99c508292c2c961e891e9655b261a0a1f0506428834af5931fff0fe89c32481921ef92c649f324134d42c985c4878c2f99308e10ae79d324a8e20a8eba64d968418de1e0505978f4f4aec158c9867094ec4d56148c98b2587b2ae1930bff0fff82f8c8ee140c9abb887a243ffe66490fd2831947e120c390eec820e4180a09a70593996843e4e0c0106a1821543d820c8904d087b2c139615cb0b258252c16962f2d3fd08206c3db61fdb0620829041b720d4d04a687a8c3e6a098cb324c7ffc2d125d7106008350c3ffe16610f6083224fc120ce104f082c9c9712092704d083014cb421ecb04e58572c3e4e164b04a582d2c3df67fa10b5d82a6c3fb6087b0fb2825342f4617450f91878f4ef214b89a79882534fb12164b0b0292a22fb130c010fa68350c10aa0b9b0fcd8296c14761efb179687e5451620a411046821ec18f60b4b0fa585dac2d360be90fb285e8c3e461e3d046a82a7419294a898400830043e9a0d43042a87b2c1ad6089b0b6d82aec2f760aa10fb2829042f46098d0bea9f424147a1e3d0f91857ec16961e3b1458826b417d20dad0f949cfc411020d150468973842d8236d1111a85c4afa131fff065e9de44516215e90ba2858ec1276172704a587d2c9962161b0bf587c9c3c721f78bf04c20043e9a0d430fff82154134e08e10ae7957c42c960d6b0f0d8226c2db60bdb0bdd87d94129a17a304c685f542c0a29f129f88845c9ee20d4b0465832f416960ccb0afd834ec3e462c250431830f4135a0dad0f1482fa43e525ce104409cfc6a542174ca9f8c2004151e7b6104409c984aac20d4f0ba282cbaabe30c0106a18292c3cd60a1b0f7d8201c422e084105478310414820c0532d0831bcff425cf10f91823143eca0c9b0f4d8252c1996081b061d836e43d46094cae78c20041a8608233230825a42df26c610ffe9fe02b1e31e3d0f915a3c61a76208ca478c350c10aa089b0b6d85eec3eca098d05d182af29ee321171e408a2c2aee30bff0fff91dc641920a66bdb8c292c2c9617bb10d08985ae6e32569040054dc6120a1705061750dc63ffe6d712eb8da30418cd6d71ab9887be42cca096528b8915c617fe1fff38b89a5c614ce16d504d35c5c617fe6f40a8b8d9ec4147e5e70a0b8c7f8c2cfa5cc0af38ca7c4b4e246713338832143fad6671bf588235a8ce30b693f5887f5ab4e31fff04d3951c4151e16212ed8831bc3c0a0b2f2ab08f4f48ec27760aa38c5c14120a0b2f2658831bab0e352210bb85a1c6176217e3050987f8c2c26179304a985dc417121f1106185dec6150a1685046b59ec63ffe0ce105d39aac416d261b10b1094ec63ffe29f12cd887c9cbb635eb10481833442c62393d04d2942c4910179b1911a8594ab3631fff0f0285c9caac23d3d34f0586c63ffe0a273f58c7c147ff55eb1852997e0416260ae305018262c130546b186698574c3f920ce8b558c7ffc174e0927064285c14120a0a270b9387c9c99630bb12ab08240c19a23f972058948842c62177104d2942c62ca6223504c1502c614a65f8105898262c6da14f3185ed932441075573185ff87ffcadc20ba705338269c17c6084d0b6a9a4c4140a3f0904939d4c45ada0a26ba98c7ffc3bf21ff90f9385c9c144a4290b498c7ffcb5a20ad90fd28fc243bb217d905938349cdba2164b0f7d8201cf86146318ba685f8c1a261fe305898574c12162af72118d520418597c31840085d343ffe6bd127e88289c450a78610ff285984d8c208810bf18344c3fc60b130ae98242c55ee0c2ca7e8ca7c43ffe0c893c3085f941b4e09f523e05af46d1020d431a068e4f411461ffd3ee8c7c8c3c7a6ac0b6e8c7ffc17b60d4d0b309c7442c4268810513827d46e5a0da6b8e8c7ffcbda20a2704fa91b441b4d5ed194f89c982dda308010ba685f8c1816387d044051b462fca22853c3056b463ffe515105138b5b4124e16890fa687ffc10aa3d2d0b25879ac14360b9b0fcd8296c14760d7b0f7d87e5413c20b270f6c95d4411aa16e1064a8347440d957518fa68350c147a1e3d04d687c8c114616610b708322412d24d510afa8974499414d51840087ffc3e06340d0b7c822043e4e16a90f68857145d8551518fe885a2418021f4d06a187ffc10aa731121488249c2c427b910b2582b2c113616db05ed82aec2f761f6506a682534118a174504c685cd4116a7791051e878f43e4615fb05a58352c3c7609ad0b70821041a520940bbc8c7d34197a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1793051982ecc1b2a0995052a85f94e28a0a98a762c2ec42e9a09430bc282374a0097ac5840082ec42e9a0943050e82b04781e08810616883042fc60a130fae823743fc616130bc9828cc12a62e0f0bb883184c97160c58ba68250c3ffe1fcd0f5e826f42cce2a5923a259d165c1e3b00a3a2c20042fc6088132a28febc15c2082ea9a2c200417620cc1056082ba42fa6091306298945cf289654596b885f4a8a8b173f34a25e5162ee20b890b185a5162e2e169f20a25c516194a164506a298612828b09772f225f9163fe21e30af22c7bbc127e0a3f236c5d91610020bb105ff87ffca00a0ba10fd0835c4140e1707062382b1c138e0a010bd8831c4d90a16213b4299e12888b1f9b052d87bec3f2a3540a422c7bd499f170458ee985f4c1826091306c9858cc18a60a99065285914c30967858ba68a7c4f50a0c2d048a8580c132a0d950bf283154830a168b0f458262c1826091305898364c2c6617d3052982a64625e0ca530c2c36443c614185a0028260c1b1616e30ff1983e2ed0b1edd04e4952044c1a0c98bd42c302c2c161fe30b09828cc1516178b1ce882d1413ba0a98b642c241c450e09f505a385f9453e209472f82960141816160b0ff18584c1516178b1f9657c163e9a15ed048a8580c132a2c890fe088b04135a7e05054585a2c3d161fe306098244c2e1616330be99241411d20c99055485b743d0e0d3d3520524163e9a1f690b0e87f747a4228b8bf02c5ffc6da2400504c187a0c1b160b8b0bc587c94154a177d0ff18304c2c260a3305c982acc3fe60b330f8c85e3414721f690b3a821e413a158058ba6830b43dba09c930a054016bf725ff924fc5001612862ced04c157fe610020c0b0b058f03c3fc6161305108574c1466088b0545830cc625e548105748febc15820c1904ca836542fca0c55052a82a64154a0b453d60527e61762094305ff87ffc97721ff504068303411ee1f9f063f821c411860ba725bc820dc2c4264f8b97cc2f6c1076164b0fa5828ec3df60c7b3fdc533e683b2084d2430553e6b1f20800b27cc2004c1f21fe32c7cc5f8c13e60881387cc23441a2a0874b07cc5d342ba6088b05458c4bca9020ae9061682874183a09950f4185f9419f94b798fe888a1c13ea08bf0bf2921e4d10217e30ff18264c15e616350f1a85df42d215979b9f88e7443fca1edd04e4859f412d941798bf18284c3fc6161305458212c2f166679b9f88e7443dba0b450b3e85b8c1545727986008292c3df617e1061582d2c115623b916645d1e62e9a09431c9e8e8b43f860c63040193b6290f3174d04ca8cb34122a4230a03cdeb2486e17fb992e888232bf7308010ba682ecc18e61fe3058985f8c18161fd3344094162977344b9361c5cee65c1e1770a9dcc3624937163b9840082ec4e37215d30be987f8c122617e30b298314c11022e0f1cb4926e617121770b8dcc20041762174d2a4082ba4185a09a9048a8307455ee088104ca85f8c142617e5062a829543fc616132890828cc12a60c330ba8830642ee264b986a282a6289730801319c8302c2c16090b0ff18584c162615d3051982a2c1866178b06898e744d1020b4504ee82204781a3faf052a8306415316339840085d34d2720a8b0f45887343fc609130ff285a542fc617d3302c5a4e61002174d351c9a20411023c0d0ff2830b41352160305748260c2ba616e30ff18362c73a16a398ba697964e7e2340d0b4a823341392167d39205b0e62e9a50390bf19cfc4681a1fe3046687f941392167d05459c902a07308013440822041a2a0d94afecc20042e9a162105ca836543fca6ed10ff18574c15d20a1d056096b02a7b30d4305ed85f6c10760c3b0b258252c3e960ccb0b5587bec2d760c7b0f4d877c43e4663190fa28a8c283b34e2127ac82d34191a1df0a76cc30b41afa0d82ab6cdc9641a9e46d985ff85ffc3ffe09d906a387c5c1aee1e9f0f9f858fc13de1e3f069f8269c167e1e49061c82f8cc8b20865212c9bd643fae228704fa830fcbeb317e51e565bd66e0b25358a7acc5aac13560bab0b2582d2c199617bb0fbd878ec17f62b24a9acc350cbcb27e59059787d14118a54990b5582eac2c960ccb055d85eec17f663190f91824f42b9e5869312c5f9668f320942af2cc5d342fc60d131c9e87f8c162615d304859520415d24a59860e830b2e4b317ff22b8878fac4b36999362c5096612121f712d5495b82d8b329f1170797b44f6c26960b22cc300410c216613fcc5616611360a9b331085a6ae0b379a1318054166a902605985749016647420c2cbfccc353cb73209432e8c9b4643c0a0b2f23cccf25c16864a18adccc35dc3d3e1fff394c8269c17fe17ff0f8b87cfc3c7e0b3f0ae79b464f5325ed10feb5e66612121f7121b85a666100217e5044088a147f5e09950ae985f4c162a1fe304899bb443d1609c931205ea666f7609f5061f8a7c4e6517299925287c5c11c24499124087d94184a5d18a64cc252c105617e0aa4cc58fc13de1df0a24cc350c17fe17ff0f9f858fc13de1e3f069f82cfcba320c250fb28226c1936169b268c8592c12961f4b0f7d85aec18f62797318cc868486331f4d042a8e042ba330c6f368cd50a4c6014d19844d8326c2c96094b052585aac3f5668190ef8524663e9a0bdd045e82af43c3a56190ef082cf42f960ccb05dd5586611b20b590fb285e6419366a1984a5827aa9433174d18978f25c2ba617d31d0582b8c3fc6091305be8302c3d160c2d04018260ab03316c5340cc2a34a0314819845e8787415795019860087b0410827fe9862087822bfd30d43052687c8ca88215daabf4c350c3f1a44e921f487c8c3df60bfb0b258332c9d523178a1f4de7a42f760c7b0b2587d2c2d56169b0ef885b143ec979e986a187d54117a0cbd05d187d9411360c9b054d87a6c2c96094b05a58332c3cb60a3b0bad8572c15b60c3b05ea89744c6d162e98fb28226c1936164b04a585aac3ff61df1054687e8a89d30d4305d2965a43be216ab04d582eac2c960b4b066587b2c16b608db05ed85eec3ef6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17930fc987f8c1826165304f98302c1b1616f30bb8829d418ea0bed05c6830b43f861fad0bd6834342c697c0d8ba68250c17fe17ff0fff87f342d7a1ebd04de836f4177a09c30ae18771c2f8e0d57060787c7c11be097f04ff82b342bfe08ff0b3382f8c3c920c390aea937d43fbd63f5840082ec411a217511d805b7d610420880a6fade7d41a6e45f5062e8213a8beb0ca118665e7d62c0a68f4acfac845c1a9608cb05a58332cc3eb15fb3478507d6d5ea09530b098284c10020c5d293a8213c2c6209052780835bad5eb0c5d0427824142e0a0d6f0f5782ec4c9ea1e310b1887c44a9eb0b510bb8593d6a7720bb0a27ac2a14f6e2211736105a3d618ba084f293a9edd43d5e17052c6a8b9e4a2ea2116a7bac350c83020bdd0fb187c8a8eeb1fc1173c5edd6caea7675054a8fe5c2fc608130ff18304c2e666fb50af98591411720831053a595d6f8ea0d6f048296354a2ea211719f485f82a2eb0d4b046582d2c199615fb069d882342e7d7675840082ec43c621f111cb499d12b4eb08010bf18594c8f6a0880a93ac2ec41b120b89203a5f1d610021793052987f8c162617e306598262c110216830fa887c9418f17075ac6a832f43c7a3754a03ac26942ee279b1212a5bed619a61733054582f24abaa1682a3dac2ec44a2e1e310f8885dc2976b1f4d06a1822b4195a0cdd296097352bb6b1717049f9d6d29b6b0c5d2f4a5d6d610020bb10ba68250c17fe17ff0fff978d42d7a09c30ae185f1c1aae0c0f0f8f8237c12fe09ff0566827342e8615ff047f8599c199e0be30aea830e4a5aa1e9d062e82a3ccfaa0c61044085f8c10260a13068987f8c18261613058985e4c14660a8b04a9830cc121642550bb887c94154a1ea504d2824242c62095105a882c241ade090532ea963542dba0cbd0fee9f5041832082f044c87ea42c7a0c250b6482fa462aa7294af1ac2ffc2ffe1fff3c1a833541a8e1f3f0f1f87bbc147e0d4f04d382cfc18720be3221a9d0d4a06a5e9505475d0d61002165520bc82202886b683504005e0d610024835341acb3dcefa948359e0787bbcc069503585b495f52c06b0801051f9fa542e9a0b9538ca8ad8aefab33910ba655f561a9e67d58ba68250cb6aa1f5d0b6e827743dba1eef21ea58f569ee24340a1eac200411020d1305898242ccbaa24a4aaeac2a943e7165d58ba69a754185a099d256a5a75617fe17ff0be38355c181e08df0aff823fc17c6174d05ff92b543d3a099d0616857fc2baa5cd4a56ad4b54147e7dc0a96ac5d3412861ebd04de92652b9ab0abd0bdd829ec2c960ccb0525858acf1ab21170bf0563562f76087b246ac592c16960a4b051d85dac422e3398afaac2ffc3ffe16070aea8571aaeab0c010fa687d2411920be8adaad31549a8208010ba68250caaaa08dd27a085a64114a0c98a6aac2d2c1a962116aaaac20042e9a08810bf18284c1a261fe30b0982c4c1326179305198342c15160c330bc58242cb9020aa538a285f9484aa4e95061682674147e7478a12ac5d3412861ebd04de85a0a98ab080105d885d34eb2a1fb1043882e24e0aa0ccd21ca5c1561002174d3fca82b3487297f95840082ec4110217e3050987f8c2c26179305458212cfb2a178b0f1885e743fe26678a1cacb744fb2b17930669878c43e2217c8bacac7bbc147e080116e8820041762179333a252656d8821e82b8cac5d3480820d95040e8e4f2fd2b2dd105d957a5613b25ce4b74ac794c50814e958bce835f412d95695a40c87d32cd2b1f4d058e87c7419795a9585d896c54fe2a73b8b94ac7d341a8616ab0475877ac17d60a1b051d87bec3be20a19066c87de4135a093d0f1c87c8c3e8a09fd0aee98ba2fe2b08010ba68594c12a61fe30b098574c1426160b282c56c5617620c6105c4858c43c621ff13e8a50c561296081abe8ac2004aa2a0ae90460979641101551585ff85ffc3ffe15d30ee982f4c3fc60c130b09829cc13660d730bb985e5415aa0d550f6e97b92cc2b080105d882ffc2ffe1fff27f28574c3ba60bd30ff18304c2c2617e30b29829cc2c6609b306b985dcc11021795056a8945c2ee20c6106a297b943dba09c90f4c53f9610020bb10ba682ba4a9025de50440826a4118225170616858c42c160b891aa65779617620bff0bff87ffc2fc60a130ff18584c3d66097305b98254c2ce60ad50bca9cee4bdcb0bb1063082e243c621ff104488205412a97ae5840085d342f260c530ff18244c2fc60c0b0be994162b9cb080105d885d348a8a53650b8087c0410220c110b38879c42f2e1e57051885e4c18a60a530ff18244c16260c0b0be9821cc13160ae92a40830b4183a4184a9b2c20041762174d33528339415ca16e5041685dbc173e165f0baf878042d9a15cd04ca82ecc2f661fb30439831cc3fc60c130b098244c162616530f69878cc3e160d8b0b19835cc191616b3062987a2c3fa60ae90b748c4bca0ca0919068c82d545c1e177105c49f912a0cb0bb105ff92e94fd4a0c61058c85dc41b1265a50b18820f416120b510b8490692974b0bb104a1827742e321fc332d285dc417121e310448833f46a6565a585d88250c1b1208250b188369416a20b090531906962cb217a8bf52c2ec415320ca506a2858c42ea21770b352c20041762174d30629c2941a92174905db85ddc2dd215d30ee985f4c3fc60c1304898594c2c660c5339dc831841a8a1f18b852d3b14be4a60a584a185f0c177e5004af92c2004176209433b1282614183e1fb1053897ee4bfb2692504ca87f942fca0c55052a9a714e08a1fe3057485f8c2ca60c0b0440826a459816925a89282ba4a9027ac4a892c574c3ba61fe306099bb442c661edd1c905d8961002174d04a1940143eba0ccd0fa193094f58a0ae90ae987f8c2fc6165329a282202984b080134e287f8c2fc61653044094f143f260c5305298304c12260b130b198322c2fa6087304c58c4bc1b2a0995052a85f9415320cfd05528360aa78b080105d88945c2ee20c6106a282e24153216310b198230418261dd305745a7161326) (ReplayFast.packedGroup 6 0x16d30fe99f772fe7b15d323588276415d14f3d868787814121d573db27a8e60c89b9473d8ba68250cf27a1ebd04de8270ca4ea7d3d0f4e9f032fa7b08010f4182a2c13161fe3058985f8c14a62568bc9ec7ffcac7a1f870bf78329c6bd6089b0b258292cec7a170f271ec317487b9763d908b8cdb2ac7b0bb104a187ffccaba63dd0ffa82034181a0a0d043882e9c147e543d062e87a3ce87b58d520ee550f6c07a675d0f4793a743c32683d9e0793104ed3a0ae10ee7580f62e9a70f9068a953e42be61fe3060985e4c17660a8b05058e5a4132a09a50ff29d204130563dda3ae90f769bba5f5cbeeec5d341286465d0616537762e9a0d150468899a4879a47cd0ff285f94185a1dd50b018b22414e941ddb1ea93572fdbb0bb10ba687ffc89ba39690bc98314cb0d21fe3048985c4c2d2609f30439826543fca17e5061687754135270f90b6087c241ac144dd8ba685a94c9ea16530ff18574c17660ae904ca826a456c55f5d84009bd7611024f5d8bf19cfc482e2340cb3aed8f54b6b9475d84009d574d0695b5d8fa68350cb1aa5cd5065e93574bc6a1ddd05ee915745cf14d5dacfa9eab2eabb77d5046890f32cabb0861060051576422e0d4b046582d2c199615fb069d880f2c2bb174d05ce8217418595e5d85ed923543fb54e5d84d2858c2ecbb0c8d0662859443c11465d8401830743f860ae90674825f4b781525d8419878cc10321658be2ec21542d564444b62ec7d341a860855055e96674df3a0da30b2587fac2db60abb04c685f742c120a090576836e2df3b0a3b0f7d88232ef3b08010b078783c2db277d505058242c879a0c130589824cc1a260881040090a7411821741324e82c943cb1459d8fff83174124d599d8fa68350c157a0cbd05ee877743c7a0a3d2f4ec7c8cffc209aca74ed7a54169d769d86498574c12e6174d0fff8abdc3db20c2d0b74879b418da5800a14ec302c2c161fe30b0985e4c12a664f523da59276100217ff2b36955b43f8260ed3df683484422e5cd52c6a8292c3c960d4b0465832f42c96094b05a58332c3fba089b05ed82f2c2bf60d3b10468be5cd43a0b7f0fa38365c2b7e08af05e79df542c0a179d0b7a93dd4141675b521e685d3c18260d51046085d042db26b81049987f143cb16a1d8fa68350c3bc2090912c283534129a1e7506d187c8c187a09ad0eee85c5c128e47ed0b0282344127e67ed05d88250c101a0c0d04389c3e42be60c13374a59fb6879a77d4a3f6c5814bb697bed867382e3c3d1e0c8739765cfb617e273b8a9f6c5aac3d5609ab05d58592c12960b4b066585eec17961e3b05fd832f4411a2f972f1a835043bc161ed8f7d877ec2c961f4b0f7585bac576176ed8f298254c18261613055982ccc14721fb8a576da8643f7572ed8b0285bd4efaa42ed86058582c12161fe30b0982c4c2f26095306899e3b6c9ea7370ac76c21043d4248c905255c3b6169a247b06a6583b63df25f6d0f479f9b2bedb0bb10b8294dc4195e172f0af38261c2dea77d521e68302c2c16090b05a887f8c2c260b130bc98254c1a265870aab6c2ec4b55a5a6d329687be4fcda170529b8832bc2bce09873fd65f9b617620ce705c78321cc0da090eab36c7d341a860cdd2e6a85e3ab4db080105d89e1b417421fa106438331cb9aa16dd0bce82674efaa48c106058d8442d31786db83690eb419ce77cd0af35c1b6171e77cd0657581b63c0a0d0f3fd6ddf542dea0c0b0b058242c3fc61613058985e4c12a60d13327a8fe5c2c6252212a7a50eb610020bb13f96858142f3a77d50b7a8302c2c16090b0ff18584c162617930669828cc12a60c3306899dcb42f925c81063085dc44a2e0880bd56c8b04e0e95aad8bdf87a3cef9a172eb956c250cefaa177d06058582c3fc6161305458212c2f1648ad0b418300c3f860d0d27c6522b659da0942b856c5d342f9a7c0cb056c2c4c121677d4bf96ddf545fc23f96b796decb42fc14f2d96e885e4aee5b16dd236055cb618c20b890448978b2f65b1f4d06a187f2c2c56164b06659d0b2c65b0d0f0f028243c2efa0c913316878c42c724fccb296dc8b42fc1452d846885d44e25a63f50448904b2e25b080105d8831847601412db1fa82e24bc5b0b0d0f18820243f260c130fa9598b61a660b333d16c7f8c2c26179304a9940b2e45b1f4d06a187f2c2c5633050b258332c2c1e742d851d87bec14f6243ca216c78cc12661fe3060985e4c3ca6502db27a878c2c05b0905173c500b62db233a11c4882a62df9b22c117cb53f36522e08b8bbe6c5c145cf157cd8b1282f743e4547cd8fb99773411e55bcd857985bcc3fc60c130b2987e4cab9943cd86058582cbb9b1fe30b0985e4c12a655cdb27a858c2cb9b174d32c69d534119a1fad05d69eb342c620a31327a820d42ca60d530ff18244c12e60b730f3999d32f59b0bb10bc987e4c10a61fe306098584c2ca608d306d9829cc13e60d8b06b985dccc9ea177125a694334ce9a670d04a154336100209430b3a99d341a1a1fc30412822243e821714b3a6c2ffc2ffe1fff056a85e543ca94b4d84a182ffc2ffe1fff05c682b542f2a1fc3068687952ea9b0bb10ba68250c17fe17ff0fff991343faa0a35061a828c42f261f93042987f8c182616130b29829cc13e60c0b06c5835cc2ee617710616877b417da167505c682b542f2a1fc3065187952c89b174d3bc6858c4134a64f50b298254c3fc6161305458582c185a1ded0b4153e3613ba0aa2bbc6c20041762174d0bc987f8c2fc617130b29827cc181617710616877b42fda0bed0b3a87c242d820880b2c6c20041762174d04a19ec343bda548d0bc987e4c3fc60c130bf18594c11a609f306058362c2de664f50bb8830b43f5a17ad0b1a8343411021fc30f318598c11121f41043a552362e9a09430b18993d42ca6095305a987f8c2c260b1305798582c3f160c2d0fd685eb42c6a670d86868300c3f857b0d8ba69a4342c6209a5327a8594c3ca609530ff18304c2c260a8b0af98582c14ea0bed061685eb42d05690d85d885d341286))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f650b258252c169609c5068d82e6c3f360a5b051d8206c3db60cfb0fca8263410461ea319f58598415c21e4306218779c13ce0d250b26832442db20b032216826b4192a0dad046a830b43fba17ed0f2c59e4e15ce6593058b5ee4e111a5b938f9187bec2c960abb0bdd87d54c631439386a182154df3a0abd0b258368c2db6098cb2c9d0bb4d8465e94bcc9c7a741aba0b172f4a82b9ae3271fff31b18209c2c4e08a7055382e9c10ce166724f18349c9926092704ec94a4c3d3a70a53ba154a4e3ffe1ea7217687ffc3d4e6c2328025324e3ffe0a8506ae9edc4b0b2484506d39f44ce18677132f8987dc4109a711304a657c4e3ffe1ea7330990f72ee271f6504e29ec4ced061df0bd89c7ffc12121e25051289b04164e1f2706689744afa270d452b965744e1002165304a987f8c2c2617930509828c4192276ed06d482202e2270d43042a82e942f4648f104c68592c3db66f9d04a587eeacc2708010ba68350c3ffe1df13b4182fc42c121f450b62825342e4e0d8d0fc6832443e46442d0f7d8592c157617bb0fbd98c64157a1fdd069e99304a6520b2706d68310c2db20c2d0ffe82fb42fda65e30f2c9378c2f261fe30bf1827cc110208d10b3a5378e5c1e0a3104689a582cbc717250be2878c44d823a4d0bc95278e18021f4d06a187ffc10aa1ea721ee87a74b33a17bb0fdd821ec18f6164b04a582d2c3e960a4b0ee5823ac3f360a5b051d85cec3df61fab04f587b6c3ff6176b0b4d87e5485da6c23049382a14908a77630ef88331487061f64bbb1c350c10aa1f71042682784129a161904c682b141b461798b1b1d13d4da86080105d887d3419c21df105f8925f4129a090d0b0482a34191a0a0926e192a8c4ba2402333c188284df3a0abd065e82d2c2c961fdd069e828f418360abb04d694ca415da1661226198e8c80c6081106088284419ce16e70af3828c43d9216450fc98c45c2e714063840085d34a7460b490ba485ddc16ee1737055b87adc116e09d90648910b414b153a3a0d19728ac7470bb104a1826141b0a0b850bc2857bc161e0a4f051785b3c67421ec90648878cc2e721fe30b995068e176209430406830343dbe172f045f953e42fca0c910ff182bcc3c694aa3851d8e8442c961e3d055d85eecc6315ca38ba687d3480463a1133c188284df3a0abd065e82d2c2c961fdd069e828f41836089b055d826b4a6520dad057685984898651230b078783c109e0b8f0b478323c121e70c30b6c90f74192216450616910b42fda1e5904e285c942b8a632d0fb25448e2e9a70c3211187f7c3bbe094f04e785b7c1a5e7c6906168276419225f430bf6910b43eca09c50f2c5088e98466c23326190f72d84770ad30ae5308e2e9a0943046e87d3c157e17cf065782764192278c32216832a414b14023860087d343c7a0cbd0bdd821ec7a42164b05a582e6c100e7c5d0ae582704192a1ea1044e8290419c617a52bbe5370e1002174d06a1833943dca0a170bb782e7c3e1e0c9f0b278267c13b253650f4e9730c3c6a16350648829f43c5e08852c2c87d94d8ba087b33c182d2c16c60cfb06215730e15e65bcd0ff185d442ca63f80b261d7a54199d44c38442836e2f18708010b22914b4eb7a0880b861c2ec42c1643cd0b0985d444a995f4385829973419a2086ebba1deb94cc2957438b55826ac1756164b05a58332c2f761e3b05fd9fee2c68743dd0fa782e3c13b25364b6a1d090c828625d1051d878ec1a7622c10b2582d2c19961eeb05758232cf4854143acce85eec3f763d210b258252c149666438475827acf4873c3d2d21c3004198a1f610570821042c327800a121c5aac1356164b05a585eec3c7625d12cce5910e8e7a52750f4182a2c13161fe3058985f8c2ca60a532d3a87abc2e0a1e050427922041add678386a185eec18f6164b0fa587bec10761f23054682532870741830f9182a3417ba0b4d0fd182e0c15fa09ad051e9460c10824a03061487fa2a3071e690f8a85a7283070c010f1e87e34124a6c82a741c2f04192976838600821543eca74830f1e87e34124a0cbd0bdd8592c3b961f9b052d87e54d90708d505e085782e9070801060087d34ea066f9d065e82af42c960d3d051e829ac1ad61feb055d87deca6520c433ede825e42ef217e905f48290415da08410b94835043d721711044085f8cf45a0a12ba81c30043e9a0d430bdd87eec10f6164b04a582d2c1a360a3b0f7d87eac2ed61f23054694064794a17e90ff48a7a410824ec106925280effd20c00b901c7c8c3c7a1f8d067182354113a1f61064a5300e3e9a0bdd31b495a541a7a09ad0b0c8970ad0070d430fe5820ac18560a2b0b158592c12960b4b0fa58332c2d561e5b051d87bec13d6175b0ae582b6c10760a7b0ef882f54587e72fd31b49d7f63f1a1f22aafec904445823d210bf087f2c1856164b05a585aacddfa0adb0ef887e34e5f96efd86a185aac3df617e10ef887c8c10560a8d18f18252c3ff572fda7be82532a5fb1e3d0fc6832f42f761fbb043d831ec14f6164b04a582d2c3e960ccb052585aac3f560adb041d858ac3be217e1280c93df61a9a0c8d05fa55df63e9a0d430bdd87eec10f6164b04a582d2c17d60b9b273e9f17410361e7b067d8589416c60c95049c8310c145a16b90bfe525f63f1a1f612a3e82194b37a4e7d0b2585eec60594e7d86008350c149616ab0f7d9be7410821df10f9187eec14f60a8d04a58332c3f56162b0f04831042fc1547d86008350cf6e2502127ac821042fc21df1062087d54b77a25d1065e85eec3f76164b04a587bec3f5658190f9156ef614761e3b0b2582d2c2f564ea9105096902fb7b0d25044185c6c1696177abadec5f8cd0e21fe30bc98b83af37b164b0bdd566f64ba208430f1d8abcc169951bd848487dc480f141bd84ec9d912fd7b0bff0bff87ffc3efe0c390fd355af617fe1fff0b03830e42b8d5abd8b258292c422d4abd85ff8305c8e7a0d1eb15ed4dc49e7942bd8bc98314c14a61fe3048982c4c18160d8b04398262c915a099506c18260c3fca) (ReplayFast.packedGroup 6 0xa530ff18244c16260d8b0be98262c915a0ae920028db441b060c1d2d2554daeb5160800b1b5c5d342ca60b530ff182c4c2ba60a8b0fc582ba4800a39d12456830747a620d82b8b5c30043be20cc50f60998ac14826c2ab735dbcb4c2964a6b2b35dc6ac1a260b130485823d496e64f5ca535c23d4e4d7762b04a7989ae13b2637325b9971aef5ca5a94b635c2ffc2ffe1fff05bf85dfc3efe08ff0fa38231c1b2e0b97057b87fbc18be15bf0fd39faac3cca0a490bc482124146e1df10b55826ac17565dcb0b2582d2c1996174f06b585eec1a961e3b05fd85814157a208d20d58363ca35615deb8d5db7d4100151ab862e85bd4999541ab908b9d62afd5717ff341587dc417e26aab235585814146d46ab8bff917d4140a0d8eb555c5ffcbc560a3722fa8363c9a566f2d0ba78577c2ffe614b23959a2042fc60a13068987f8c2c260b13068582a2c2f16090b30ae99cacae56772b9b0b822baae571f051e9259cae3cea5978a395d4cac3e8a1f051e92879d418ba6458a995c5ffc115e6d2b0f3a831746c2d6d2b862e92c029a5709211c508bebc14961e4b06a59f7cc2c96094b05a585eec179615fb23a5832f2bc574c2b3715d8d049c571f7531ee5d8aeadb2562bb1b998572cc570cbd3e158592c3dd60d9905ac877842c320bcb04a5833aaf8570a3b0f7d9a72ad85758ed0600530aec6823f97068982c4c121616f53bea93d72d05717ff31e58363c8bea0a370b0298d042dea63dd0fe08fe5c2fc60d130ff182c4c1516090b3bea9af04c05a166eb1e5c3004a3961ec136a55772e2d5609ab05d58592c16960ccb0bdd878ec17f669cb855e9b62c197971cbb26588892a3970a050bff99b2c146e64cb2b658e284fbe61e3eab65c8894b59566cb8bff90b2c6fba5acbaaa5877c42d56164b0bdd9852ca19542cb8bff87f043c7e45f322655332e2c426944ba65c7be4c99554cb85fd88232c99708652b645132e2ffe599d0aef833843be216f529f65432e3be21eab04d582eac12960b4b066582f2c3c760bfb23a5cbe5c3bc17b4b8f449052c12996b4b8fa68350ca65216a3047687aec2bfa0b4b04bd5b52e16c235e0a6a5c7b242c8a0cb8aaa5c32f42f76164b118f5e52e1a865fe90f91907cc3df679bd2cce5852ebde617e0a0a5c368c13197e4b86a1821542fba64c106d187d94129a098918a65e92eeb160abcad25c5d3412860c0b06c5830b42cfa1fc2a125c200417621f111d805b12e2e9a29a904a15d12e10027f8b0ff182a2c2d0648ad05c585e2c1826161305598284c9f157f8b840085f8c19664f8b9eb682202ef17080105d882e842f421fa10b438261c1b0e1e870b22857148059438b84d2993d4f3620d82b6c5c7d34507a0d42bac5c7d342fd21fe9334a82bb41359598b86a1821543f360a5b0f7d87e543e461e3d046a57a2e9eba568ab745c2d341a9a0c8d13ce55a2e100234ad327a9aa2cb5175c210b185aa2e2f260a530ff182c4c1b16098b1f965f22e3ffe1ea722ce90f72991746f306009d3cc87e60c813205832f43fba0d3d3c6a9efcc10020bb105ff85ffc3ffe4c0b27f99382c129e0c8f068b87f7c3dbe1ddf04ec9dd0c3f3a4b7306058582c121643cd0ff18584c162617930f59825cc16e609530b398344c15aa1795044097b941aa21770a705d982c19ce4db50b735982e94160c5d385682e3c3d1e779ca505d482c9d3a1e8ea905c5d34128663430f5e826f43d866442a605c293c15de4db505875902e2f761fbb1e908592c129616ab0f7d87eac19c21df125f985824a5fa4e7ca7f9c59dc2e6e4db5045b59fce1a2e2f7d0af35efce3e1e0c9f26da8593a97e70d432501825342d8a75fca1f9cb32418017df385258352c1196164b05a58332c2f7661f4a2f9c5eec2c9616ab1e1e5a7ce17b6083b0b2587d2c18f66f9ca0f9c350c3f1a5b92af79c7f2c2c56164b0665829ecdf3966f3bbea90f728de77b2d2cce85eec3f76164b04a58292c2d5608eb04f599574e1e678d53a79c7d9c102e1fe10f0b87a5c10ae0d572479d8f74162d70f386709ddcc3fc21f67040b8785c3d2e0d5733b95ddce3be25a430bf059dce10ae0ae7058b90bb4d84643dca5b9c5d341b3a1f9d061658dce879a08d11e075f5ce180272f92ba18218418021fff38c987f843c220911068887d9c102e1e170f4b8215c1aae0a810f40823c415e20c2727199becc3d3a0d5d12e882974162e0ae7051d858ec3c76164b04a582d2c2f760bcb04b58586c2bf60ae104f3825a4cb420be7058282be43ef2178338765bece1a86599d0bdd87eec10f60c7b0b258252c16961f4b04758286c1a360a3b0f7d859ac13d6081b0f6d87fec19f6169b3e9982b9cad66094d0fc687c8c158a0bdd057087e8c2c3216fd057e8bffaad670d43042a9bccc110a0b050ef382f9c19a27f33265987c8c131a1f8d0f7a8353299670943045182234192e0c91051885e4c3fc60cb306c587f0c1a060bc5053c5fcce11520ae104f35bcce10aa7e33064b8263467d61de7064882c5c15c242ed36118279cb0d242c93e345f4ce150a593306a182d34129a1f8d0f9182b1415c27352ac99c2154fc66711304c6944ce17ba0ae10b0c85e62fc670d4324309b8ce111a75fca719c350c3dce799333c982a14a0425859058b90bb4b8661ef5243082d343f1a7b92ae19c5d341a860855064b85f94bda6439338899e54c2f761fbb043d87d942c96094b05a58346c1476166b040d8366c3db60b3b0bb5833ec142a098d04118368c3d4633eb05708310c3bce0d253da9832442c8a0bb906d6827b4cc5a1639061685b24122a173934e082652bda70b4d04a687e34605a1f4d06a1821542f761fbb043d8592c12960b4b050d8346c14760d7b0f7d859ac1b360b3b0ffd85dac19f61f23050a85f8415c2735305d282e8c134608c506219ed4c145a09ed044187ba43ef17b538fa685ca4135a0c9d05f45cd4e3e9a1f6506929354c17060afd18c482be29aa71f4d0fd18310c2bba0b0304d65e54e2e9a1f4d06a182154872671130bdd87eec10f6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa3f301e9a0f2e18f0cc50bcc5431e2dea4e3cb063c7d84d85540c78fba90f72fe8f0bff0aff8295c123e0d5f063f82bfc868d47478b5582eac2c960ccb05ed82fec169a6e3306a650d1eff0e1f752b1582004d88e176920c387f8c2f260cd305d9825ccbfb24147056095cf472d14147840082ec42e9a088105098344c2c260b1304a9859cc121664f50bca858c43c621751212598ee4d30e3080b623c2004f08e08c1056090f348f9a7edcbc23c200417fe08810bf187f8c2ba616e90f6c91a1aff0f5a870fba9061c3fc6179306698574c12e6562b040082ec42e9a0ae904ec85a943c62396904408284c2c2609530b398b83c2ee2424b0bca9a61e3fe217f10fe487f9418da0b54a0c3c5f8c2ca60c0b327a9857417fe73712c3491a1e167e0ae10fe756a1e3eea637330ae833a42ba617d30ff18244c2fc6165306299e3b2e90f1fff23839241c160e1f070fb38589c3c921677050297c1c3cea1f753b8357c1e9e0e57070bab53c1e8eb60976bb83d876c2ead57078b109d7ac12ed47078fff8211c148e1e170bb782a9c3c920c9f05029341cd20e16f522835341e3cea45070eeb91d6c2d3d45078fe885884ebd6169eb483c8a1c3bad4907840082ec43ffe480704808368412e20a070f038331c3b8e1e490f239481c140a72070fba9081ae40f228704835481e3cea0a052103c3174d00e5dcb3f2d9bcb4128e599d0bdd87eec2c96094b33215a01e837a1686a403c5d3412861fff2cfd87af4137a1ec304e18570c2f8e1e5706ab8599c3c921fdf36fd879d4e15a0a052efd834dc8eb6173eaefdc5884c8856dfbbcfd87f44180a16210fba9d7ac2e7d79fbb0ed834dab3f71fff283d8209c184e08a705d38219c2c0e0a050fff935ec1a4e5dcb22ad9abecf5f71f890624877c2d5f754fb0f3a87ffc3d4e6cfb0fff827d4e9f60a26b67dc7ffcc6f60da6ba7dc58849c7954fb8fff8d3ec169a0d4d207d8289c11ea1fff0f5385884f91540fb8fff87f44fcf64b7b064687a9c3be264cb0544826c48b3a1fc13ebd52dee3ffe0da70f5398dee2fca459d1e565f5eefa521df0aebdde66458f21df0a6bdc786413b2417aaabddc6ac1a264f5d05898242c96e5697b86a187dc4151a1609129097fa282f74e7b3f3dc7ffcbcf717750f535b9ee2dea1ea6a73dc7ffcccf6459d0f53599eec8f61fff0f539d9148db21f890624877c42d5609ab05d58592c16960ccb0bdd878eca995647b8fff961ecec8a1ea6ac3dc7ffc2c920a270b1087a9aa0f70c010f2499574dbb61fe10f0883444102e1e97042b948ec180a6a3b2b3598eece7774b73047a98dcac777174d047a9bcecad7670bb375d85e4c3f260a530ff18304c16260c0b06c582b4c131648ad20028360c2cda7ddcb75dc58c410024f5d2e1055aeeab360801385d85ba419d209d90f739156c1a9a0d8d3a5d87f8c2f26163104609bd72e97708010bf187dcc13e608810eea8230415820874b85dc574c2fa61fe3048985f8c18a6536ab79dc5d34134a16a5327a90e2c2ca609530ff18584c2ba60a8b0b0585ba415d209830b3692962da7708010ba685f8c18164058b29dc5d3412861793052987f8c16260c0b06c58262c915a20ff20028360c9c771fc304018e9c2ac77312f0f64859142ba6260f0ee95a8ee3cea48f30b1082c5aa4770d6731ed879d42bea09f5064b82c5c3e2e0a05062e85f9453e23c0d19168779c3e0a403b2e0d87b9a80771f4d2cce85d142f761fbb0b258252c11d609eb040d879ec3d7216b90f76944cc2bf963dbbb6d8ac6a87b70d4305a68ac841a996ddbab6d879d48bb60c050fba97d6a8bb70bb138ed859c412ce49db850288a1ae3b761db05029cb6ac3b7475b050287bbc450d5edb84a182f0c195e76db8bfc88a1aadb75cdb216d82814e5b6475b049f95d6cb6b572db84eb858dc106e665aa16dc259c8eb61716ae6dc7f44180a5f5b0b109d7ac2e2e093f3fad5e36e176608730ff18244c2fc6165306299036ec9ea536abfadc7bbcb6b55f5b85778345c3dbe1ddf332d55d6e13ae1eef23addf7cc7142614aadadd996ceab608371143879d43dbe0c5d26ad9bcb4fcb638a0a6add706c169d755b8fe89c56c3eea1edea2adc2f6c1076164b0fa5831ecf855715bb72d9bcb43f8275eb051f5f96e149679bd3a0d5b96e169e09d90f6f83174c149665bbc8d85eec3f76087b063d829ec2c96094b05a587d2c19960a4b0ee585aac11d60b9b04ed828ec2e761efb040387eac13d61edb056d85a6c1076162b3c4d87f44b7363d21278d87f043cea75eaadcdd2a6c169a0d4d1e9087f04cb361e890ef8832348b36762b0b6f9566ec6e66a9ab2cdc7a24b335459b8fba82dd42dbd599b860087d341a861df10662829342ec60d630f6082104112a1de105209926c1b321ddd06ac9a002d5374b732f4552a6e3cea17e10fe09c9acf63665eb31b992dcc95d61ed904708273ac9370c01052087e62f1373d211c5085f5c3fae4f1b0f3a9fc6c3ee245f2bf8ddddcc19ae09d927f553c6e1a860b4d06a6821343f1a2140bd8dc30041a861df10662940643d820a8d0b26832343bc21f23049e824945ac20ce30fc182fd2f2370abd065e9306c450e1e7504fa9c86c71420a4b0f259f7cce836164b04a585b6c17b60abb0aed99fac629a39e0b90ddbcb4c2960adf210dc31741a9e5c1b84ec94012d8371f7138e55306eefd6681aba0dc352c11960b4b0665857ec1a7669cab40dc7f5c1a7a599d35f582b5c19ae1e750beb87b649fd70c5d28025dfaedcd61fc12df559fae1a8608550fb89ed2ab7d708f52ef55afae1a8669f30f1e82d341a9a0da304269e52abbd772eb32f5957acebd77d733d75557ae8dd6762ab2f5d58aca37945ebb1b992dcaf3d70d43042a82d341a9a0da304c68b7042c9616dabf75c2ec42fc60a130ff18584c2f260953349051baebb96716abd75d7bccd3e67df3264552bae9eba68eab975c7d341a86626b04a782f743bba637325b993d74d1d61ed904e7824f42c7a5e9cb475c5d34c6d664f529b585e4c18a6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dbf0fd38e3dcd8d61e9d22078577afc1f0bff0fff87924104e16270f138229c194e0aa70b5382e9c2f4e086706338299c2cce1e670503915c43ffe74870f4e87a9c881f162120635e03e2ffe1fff0b0387924118d700fb2ae8200417620bff0bff87ffcb56e0901068082c0412e20d7105038781c2e0e1787062385d1c3e8e0cc705638271c3b8e0bc7061c82f8c2baa49070f4e927dc2c421e46a4fbdd3dc174a1e470b7a913dc198a0ac504a387d341a8608550670877c43d560dab05d58252c3e960ccb0bcd8596c180e0c5b05fd87e54e40574f7b13b879d4f1ee44f7b4038791af1ef68f736a18251ad1ef29f10f238251ccaee0ce12afe9a00c96ee164b052585aac11d61df13bb9955dc2bd61f4b063552dde2f561eeb0570955dc3be20dab0fa585bac2c324c373063555deecba60c6b2bbc2154168e0bf50bf28236c19b60adb04ca8592c12960b4b0f0a8292c2d5608eb0fcd8296c3df609eb061587f6c3f2a777304268d502c4ef7eb70f2385bd4d00e0d4304a383384abfa68033adb9cedc1a9a4f1b0fc685aac13560dab0f918592c16961f4b0f6587bac16b608db0bdd8256c3c7616eb05ea9300ae76f0bdb0bed8592c12960a4b0b55823ac13d67772badbc7bec2bf61dfb05fd8592c16961f4b066587bac1a9616eb05d59ddcafd6f25d1051d878ec2c960b4b05ed826ac2bf64f1b04a356ade2ffe68b705bf823fc1b2e0af70ff78317c2b7e58b6b65bc350c2c4a0a250f91877c417ba168d0fd1562deacd66e2ab45bd5cdc2fea16970fbb82fbc2f3e1fbf04bf9dcdc2c4209debb9bd38ac13bd5737860082ffc3ffe4a3704728585c122e0c770fb7833bc3f3e095f05af8237c2d020d810b53857541872566b349b564de9c560a9eb49bc2a7c17621f75266b87a7ce7ae164b0b5582b8419c21ecf0ef8961a4e8d273ecbd1bc350c111a16a3065a528de886e1e850ff385edc11de17ef0b0f87c7ce86d4c37a20083002e86f566b271585bbac86f0abb3feb510debbae09490bb387edc14ee08f70afb8303cacd663d6bfebc350c17b617bb05a6822f41b464318b3ebc21542db60bdb04c682d32d7af0abd21ed832f2e7af1ecb0f5089e02c7af08f531b999bcc3ced5dd785ff87ffcf5ae1fe10fb38205c3c2e1e97042b8315c2cae0d5705ab8309c17c615d5061c9d21c3d3a08f527ae9c6ac87ba0b16bd6bc7ffcc9ae08270b138229c154e0ba704338599cacd673bb3a6b5335e3eea562aba6bc7ffc818e1ea6b26bd15c417fe775705f1857fc14ae0bf7048f8357c18fe0aff05ff85f7c2c4250c6bbabd325c2cee08f52b2b9955c2d7a09570b8f87d7c3cfe1eff2abd50d5e18027f410ef08570415f14d578ba68250c41fe4e3ab2abc345c3dbe0c9f38d582bbc17fe17df0eef87f7cecae1e9d27ae5795e17fe15ff057f93d72ecaf0c392c2b5595e17fe60570f4e9c95c187215ff052b9f15ae4af0bff342b9c2b4e8ae7c57848f8357c18fe0aff22f55d15eb0ae171f0faf879fc3dfe45eaac2bc2f7ce90d685785ff87e5c14ae09573a435815e1a2e0c9f0fef95e5c15de1edf0eef97d72af2f1edf05778777c1002799704d482304de7616310bc98294c3fc60b1306c58262c915a400506c18300cb4957997a4cb9bcece32e5196a4cbc2764b8d57197b29d8a5a2a32f6373046892bac2c621ea50bc987e4c18a60a530ff18304c12260b1306c582b4c2fa6098b1ce8833a41b06167d0fe45b25e17fe17dea64bc2ffc2c42471705ec85764187215ff052b82fdc123e0d5f063f82bfc119e1fcf0fba958acb0d2463132349036a8e2f08010ba682ffcb7ce0d4905a485d2416ce0bb70bbb87bdc13ee0bf70ffb8203c2c021dcd3a4387a7419d215d30be987f8c122616930b29878cc3e160d8b062987a2cc9ea1f7505d88350c17fe1fff0f18858c45c1e0cd104bb85dc412c209b705f887c443d6e400527f98e7446da217450f0287ff41146083d33f387d941136164b0f7d8201cfba167e784e28309412b20ab6adf3c20042e9a7f4734738339415ca0a170bb782e7c2cbe1e5f0baf87d7c3c0216cd0ae691c1c3d3a1f7504ca82ecc2f660873063987f8c1826091305898594c3da60d8b05698314c3d161fd3327a878c42c627bf30f0c922b4800a0d832c73833a42dd217b90f6c85ea2b1cf0b390fe45a39e2e9a09433db385af43d7a09bd0f618270c2b861e5704ff9d21c3d3a1f7532215ed9e2e9a0943235385d743b860bc30bcb87bfc199a1ecd0fa182b0ce90e1e9d040087dd4f1b6093f31a18786484ce0d152796820045c1e088105d885f8c14267eeb0ff18584c11160a8b04a99df1cc9ea17713b80833f284cf0bb10bff826542fca51a717079b69c808217e304098284c3c261fe306098584c12260cd30ae98274c2be61ff304a9833cc2f1a64f50bb8877543f6a1e310f888240cfe7a1fc90bd487b642dd16da784688e5a4f38e0a310b5282e2487161fe304c98574c8b8e0d90a8d3c20042f260c530ff18244c2fc617d304408febc15c217cea353c2004176240a70408830442ce21e710fcb8255ce90e1e9d0fba828c42f260a530ff182c4c1b16098b1b6890af4915a09152d258360a814f5d270f4e985741816160b048587f8c2c260b130bc98254c1a261f75170790c9c17127370a193ce6846882507aae93c2ec4128662c705b887ec414e20cc30b6187dd48f8e7126a493c2764bf717127840085ffc110217e304098284c1a261fe306098584c16260c930bc982ecc12e61df3054587fcc12a61673048585e542f1a78270bf287f945832091510605e09e2e9a17ff0fff8265490f2091505308b304ef8e086d06be87c3416a977c78f418360c2f6a4e5ca3e3c23441a2a61c70bf29e71c3fc609930bc98574c151639690518826942d4a0d9106c19171e167216e8bce3c5ffc3ee609f30bf9877542f1a0874b0e3c5d34781a21cd196682ecc10e61fe304898314c72d209a50b528360c15d216e90b369b4eac58f0bb104a19031c3fea080d0606828343cfe08710fba93a743c32) (ReplayFast.packedGroup 6 0xbe30f7d8595c14ce164b2fe489e02bb7f0bff0fff9aafcc57e1e850bc387f9c182e17b7047785fbc2c3e0d1f065393afc56b622870bfc858ba9d7f1e7504fa85bbc3bde46bf8bf28281418ba3cacb55fc7ffc132e17a71e699ed02c57f0bff0fff9e8fc104e0c270b138229c154e0ba704338299c2cce0a0738579d21c3d3a793f04fa892948a7e1775050293d74d102653f359f877c4aa7e7998b59fc7e44191a0b4d05ed85f6c2c96094b0f2d87eac17aa765d1985554fec9967d7ab29fd1d1c1a85453f8bba9d8faf27f1fff06d385f9412ea0a051e56544fe2e5608ab0b2582d2c2d561efb0fed93c6aec7f1fff069382764140a5004bd1fd8fbce15e7c9f3f4f9e67ce90e1e9d2a2f93d7cf9de1e7504fa980fc3e0a22251e908bebcb07f7bcf1d688a7ac2d5640df0f55580fec7be0a05360d9932c6ede1df11e908592c3d5609ab055d8252c169615db0f1d8c53475a163df8fb88bebcf79e1ef9043283414166208b137cf8dd3410560a2b0b158252c3e960ccb0b5d85a6c14f62571048682a347f8267f3218c85cf4127a1661346f9d37c85be2b0d04bb9637a85bf08010ba683394133e177d10165d37e1762094306c285e145cc215eeac6fd13dc843568df865787adc145e1e2f04c39086a81bf164b04a582aec2bb6314ca7afda97ccebe09f52e7759d7e3e9a0d432d2f87dc4198a17e10fe5820ac1456162b0b258252c3e960ccb051d87bec100e1fab04f585a6c14f62c3f045e835b417ba09ad0f9182474ecbe23b119685d97e3df217a532008d2447b920ce2ad2fdd32c55356a5f8f828ad6c2e8a22251e90827d4e05e179117d7895c42c9a3ad0aa2fcf48445820a05360d9900413ea405f1af05c17e1a86085504c6900ba80bf4b9f3bcf93e7cf79d6f9f9f3e87aba9f3f08651eb85de7e151a17e11fe0820ac3c7a094b0b5d90c62973f0c010fa68350c2fc20cc50fe58592c17366efd041187e34b3160d1d27415e67e17fe09c7052b82fdc123e0d5f063f82bfcdd3d7e9f8afa85a14ee5d6e9f85ff8281418ba1775059f890442fc21fcb0b2585aac3df64f1b04fa97d642d7d7c9f86a182ffc10aa1fc10b908248471420a4b0f258352c2e9608cb0b258252c16961f4b066585eac11360bdb055d85eec2f36165b0aed826ac10b615fb06ad834ec3f2a0bd5360f857fc138e0a5705fb8247c1abe0c7f057f8281418ba17752f2b8a7c4a0720b3f24c793c6c119e09f50f98832c42d7e7d7b0bf287dc4198a09950fb2878243c2a164d105087d8c11a96c1fba438dd044ba21e9d1cf082814903e1f7132659e0ba903f0d430ef88c534149a0cc504118238c3eca0d050f82832c42e625edb11438922c176e15ef0bba85f94573963ef860082ffc3fc21e1106888781c3ece08170f0b87a5c10ae165706ab948ecc7b61e9d0f3a827d4162e0c970bf282814fade56efa7ae8f034808146ef86a187e343e460bdd057087d542c3208bd257685e62f9df2b5b2e77c281462756cef85ff87ffc2eae0937061b8575c17ae0b370eeb834dc13ae09670b1b820dc1a0e0d6705138241c17c670af0aea9d21c3d3a5aaf0fe09e6bc2eea7faf05029b5bcb95d7d6f8ba69c63c12856d6f842a87f5c19c21df134019d6dce76e16ab0f55826ac1b56164b04a582d2c3e961ecb0f7582d6c11b617bb0bcd8596c180e095b0f1d85bac18b60bd50fca931bc96ee4c0305fa99f5a98df0c010fa68350c10ca0ba5056295fa43e461e3d0671823543d82091d064a5febe10aa25d1051d878ec2c960b4b044d85b6c17b609ab0ef8996bc3df217f90afc85b5c3dae0a250fb2823143d1248611802596beb95e6d430feb5e6be17e20a050bba8200417624f5d0feb8598415c20ad73a34822042ee20ca9068a8febc15a221c2ad57c8b044ba20a05215787dc42eea6caea157c5dd4f33235e0ae57d706c19ad6cafa7ae8a7c4a072498f0feb8335c198a55fcac57c7ffc2c921e4905135c2be2fae1fff2f9787a9a815f2c791e81826c2be5f0bff39a091cbc2fbd772f9e698ef04433629eaa397c2f8c2cee532f25975acbe43361df0a597c2bbc107e49daa997ce5342bea1e4705778777c3fbe0c9f041f82814beb61e9d34178e28412420cb10f988292c3c960d4b0b258252c169617ab044d85b6c17b60abb0bdd82f2c2f36165b0aed836ec1356085b0afd8dd0459c2164d3c1787dc4629a0cc50f045e0be3be209892f645a0bed8365fcf3817c77c42d562d7f04d5500be3e461f8d04a657f3e17e22faf3de7834143e0a086f1299834baf79f1f4d06a18f4844f02164b04ed9c9e475a20a4d0bb1822f41ada33b0bae7c2ffc2ffe1fff05bf87dfc11fe0cff0fa38231c1b2e0b97057b87fbc103e0c5f052f856fc3b7e1fa7051b82924999e39010f7d857ec2c960b4b0fe58352c714254c0b667c2e4459d54ccf8bff8a3dcb19d54cf86a1858943cf233eb0f915633ed8d61e9d05029ed3c3f826c1b2ba782fc49e9e572b3d4753d3e2ffe1e7533a755d3ec9962a9ab3a7c577c9eba6880bda7c5ffc2bbe17ff3a27879d489020d390f829093c3ee217910fa293d7453e2503924c78b92c2e9e1f652d479b93c714237ff0431858948a02166eb727c5f844ae21fcb041587cd42c96094b0b5582fac3df6081b0ffd9b2dccc81424f8bff9113af89f38a106a582d2c13563c3cba27c5ffcf09e64cb2227c8b7c5535784f86a185ffc3ee20bf13d4787c142f221f4512ff85dd49eba29f1172587d94a072498f0ba79c80414960d4b04658592c16960ccb0fe585cac2f7615fb069d85f843d622c3f0b908a244af9a08bca4c7c27648971718f85d9821cc3fc6091306058362c3d1648ad20028360c745a0d7d21e05ea3e2ffe772aad47c350c10aa179117d79923c2fc238a105258592c2f561eeb0b6d85eecfe1d648f86a1821541056162b04a58332c3f5609eb0f6d829ecfe1f1e09161f87a341b4608bcbb87c2ffc2ffe1fff0fe883014e01e176506b29f83c16fe1f7f047f833fc3e8e0d97057b85bdc3fde081f062f8297c2b7e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x172b06558592c3e960a3b0fb58a2c4f495bca18b02b9f03b943eca1521082f7bd94317ff32aead284172efa21058b6d28617fe17ff0fffb4285f4420b7f0fbf85bdc103e0a5f0edf87e9d614228f773e085d94d8d5b0a18f4eba903a143634105ff87ffd1e4217651c8082f8c3df60aff05338592def02734113c063c8617fe1fff4b9082d7d6c4197218fff82a7c2dde09df5d909cd043d4dbb218fff879dc3d4e1e497a2082b7b96431f4d06a197354197ac6214c908845c1a420a4b0f258232c2c96094b06658786c11360abb05e58576c1b760d3b3f258be5c145a0b3d0ef087d8c3ee22c250fb26648666daf24137e68592c3b960beb050d826ec3c7249c121ab83224144a0cf8ff10c302c2c161fe30b0982a2c2f1620ff1ce8638863be248010f1d6d88614ce1e4939a0a5103cc436f2d3f2d8845b8c4315fb26aa99a83f4430bff0fffaa88414ce1e4972106a8863ffee82106138789c194e16a70bd38219c3ccebc214e1087995c841bc218fff9dc3c124d9c21841cb9084f5f663dd0fff87f047f2e2dad786087c9bc843457164106908617fe17ff0fff85bfc2efee8210633660862ffe8dc0f410c79242baac82185ff85ffc3ffee7c10bae85b1c10ae15f70b0f8257c3f7e0aff0f7f82dfc10ce0c3905f1a5f05e882093edbe0c7f2cb57a3304cbe0ddc3c171de7c185ff85ffd0b820b651c8087bec2bf6164b05a587f2c1a96c3c1052f82f8c16bdd3c185ff85ffc3bfe0be3067f70f062ffe1fff7ae082f8c118e0b970b7b87e9cf1aa8dc1bb878363beb830bff0fff8571c2cae17f705339e3557e0185c185ff85ffc3ffed1c10eff82d7c2dfe1f7f0533afc043fb29440e8e0c5ffd2582770f04c785c3c15ce178f04478fc241b1e0c4f0f9b8213c3eead6c14d20958f3ad8363dd1fcb85f8c14260d13786087f8c2c260b13315e82a2c2f16090b24569df5413064d5706c164b06107216f5406082415b98208df646087ebbb983174d04a185ffdb48216bd0f5e826f4177a0d570607825fc13fe08ff06b79f1d551820c21296a87a74e159a8c1a0fa9910b9183f0c11fcb98f73e18317e3068987f8c16260a8b04859df54d78180c186a185ffc3ffefb410af887e14108a1f87060b821dc19de081f0f0f8227c194e4abd0fe08adb3f68317ff0fffb8d04184e1e270b5385e9c3f4e0c670b338799d3482473cf1a0f0d0411beda40e1a0f95043d3a95414ea08303dd4819d41d6a08355dd481ad41c6a085af5d4818d41b1ea88684976a5abd0bdd655062f8eea40f2a0d95742ffea94104cb833dc3b7e087f06bf97974f681a941dd20bc5041aaeda40f8a0c30043e9a17ff4b2085bdc3bee09810b9695d541ad6176b0b2582d2c17361fdb043d832f4192a8a4106bb659063e9a0d4336359735419ba4775239e6e9062d7ada41b1eea6906fe5aea41b1ee93d747f2dca418faa8353314831f553e2e7c9063e9a0d4306b582aec3fd2758b0576858ec3c76094b05a58576c2bf67e4b05ee826647461f441b1eaad106bde67df33c6a6510617fe1fff0aff8271c2b8e0a570b2b82fdc2fee091f068f8357c18fe0a7f057f8299d41020b6922fa824dd6f021e756fc06fe062c121f64efc0c5814d92e63dd1fcb8344cc15a5e56fbc0c2ffda101b78185ff85f7c2c0a16f555c08353417b6083b0b2587d2c14960a2b3c6a6ae061b1a63dd0fe08fe5c5b320a952f2b64e063ffebd811e418799b87030c4f41c0ddc3c8dfe6ceedec0c2ffc3ffef68104138589c3c4e08a7055385a9c10ce0a670b338281d5d02b9811c918353373031fff05ed87f6c1076164b05a587d2c14960a3b0bb5831ec51620abd3ac587f04e8520a270f53858142dea563cd740c7ffc124e770f7f807da063d120d4d05ed87f6c1076164b05a587d2c1496176b0515a4a05b602f2813b8783384151df281e940833841aedd2819e69b820325039f015a4082394188e1617063b87dbc3f3e095f046f82f5c2c0a17e10fe0964db69030c010fa69e35412921f49046485c1c2ece1fb7053b823dc2bee0c0f0fab877a42c0a1fc131eb742063f8263dd0bef78206d9de08d6d040c2ffc3f1ebf017f80d9efcd9ddbf0185ff9dc3c3f1d9f0186508322450f1af0186a687a7c109a1df10b55994fc2c9679eb0bdd8beeb8e030bdb0b2585aac3be2db01867087a7b36031f717e80a2c041a0a2a70c580ce445060208ab289f82d2c15361fdb34bd82d3306032411163c7f4063f820a9f0502b38041a0a1f050b4287ebc125e0c5d0f4fa1404169a0c8d18698367b0a030d4305ed85f6c3fb6083b0b258252c16961f4b0f7d85d6c19760c7b05ae832f4157a0d3d0f1e87b3c3e464c293d1b833d41b3dce01a7ff82f6c2fb61fdb041d830ec2c96094b05a587d2c19961dcb04758346c14b61efb0fd5859ac13d608ab063d87a6c18ba177506a1b8005a8021f8d0f9182b843eaa1ecf045e87b6417ba50050f27750061a8608d50570878f42c321f23054685b143c121f650b8885e441a4a26ff049782ee41b32563b0f27780061a8656d90662877843eca0925248c87c8a9fff0b4d06a6832342c120a8d06cf85f9487fe164b0b5587bec9e361e9ea1ffc350c113617bb0fb28238c3e4609fb04a58576c1b7656ff065e990dc3d3a0a4d057087b3cc3da09750f6c85b24659a16e8ab7fc7d5411b20b3ca37fc7d341a860bff0fff99efc2d7a17bd0fde831f412460d2305e387f1c12ae0b57040785c7c3ebe1e7f0f7f858b41a5a0c230eff8799ce15e0be3253f9b5fccefe3cd31a5059dfe58160d4d05029932c86fe38a106a582d2c135636c0a1bfcef047a062878aebfcbab43be16d7f84df915fc581667d71f60835328aff3cd306a689f84140a667f10cd8e2841496164b0f9d87dec14860b5d065e87d543e7d667f868287c1416de09af062e8c34a94ff1e7504fa826fc2fca0a05062e9f5bc781a4f5d281c87cfc645a498f04d782b3c3e0a17452bdf85e443d721feb040d8592c12960a4b04158b782af7f7c4f1c1659efecaba0bff0fff976fc7202) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f6304a687d942c123d2ccfe8c7ffd9ec20a26d7e8c7ffc3df20c8568e08289b6fa31f4d06a182ffddea216ad0b5e85ef43f7a0c7d04918348c178e095705ab8203c2e3e1f5f0f3f87bfc2c5a0d2d0611877fd7ea2083f67b082cdc190a0ca104fa826fc2fcaf8d10f4e8f30410aa0a4b069585aac14360b9b0fcd8296c14761f957f6882fe4100a0b6f04d7a834410a2162904dc932641035fed1860082154fade4f5d0f9f8f484f1aa24110415830ac12960b4b0b6587eac1b361edb0b5d822ac2ed60c151664820041802174d06408325411020ce1068a877c44172099505c88363416820941046a85b2490820c290fee826bc159e177d7f108d8d4185a1edd30a07e3464f02164b052585f8410560c2b0b158252c16960ccb0b5d85dac14f62058d068c300414960a1b16ac821037ea3a851059bb3d84107def51ca20bea443dbe1e470b3b82bbc1a2e1fdf064f82c5c13be16ef0f3b917d53ca217d6cda8c5ffc3ffe08ff067f87d1c1b2e0b97057b85bdc3fde081f062f856fc3b7e1fa722faa7944146ded518bff87ffc7202d3c10f7d857ec2c960b4b0fe58352db2a20b970b7b9e3543f4dd95185ff87ffc17c615ff04e38295c2cae0bf70bfb8247c1a3e0d5f063f829fc14ce45f5049ba79462c0ab4a0f728c300417fe1fff0f3abde4520a2ba510fc08221c2fee0a0f0f1382f8da0a1ba5185ff87ffd44a21dff0ae38595c1a3e0b5f053f8299c8bea08f5049b689463ffe0be34a288591c122e0cef042f8337c2d4e0a9f5a2887dd417adb4518642832853d219451b2ae87ffcbcf60d4368288248c1a460b575428823d4166da8518642832853e023cd31de09acbba0a3fa916b48641462ffe1fff067f8231c172e16f7040f8297c3b7e1fa722fa828dc3eea6340fbc8c5ffd1322a7914c10b9e46eb9e0d8ed3c8c7ffda7220be365c88591c122e0cef042fa8e442d4dcb918fffa0e04124e0a8754c874e4617fe1dff05afa820347230c010fa6aa64411ca09e50af28779417ca0c470b0b831dc3ede1f9f04af8237c19be0d810f1682cb4111e770f05eba66473602e991e380abc03532383810627aba4313230c0105ff85ffc3ffe1f81044385bdc2fee0a0f0f1382f8df5221e76cf48e4e05160235e0d748f2a4507020ae77cf0823d411add6918b778277c162e1e7722fa823d42fadfa91f94887a14102e1fb705f7a2a4595238381058762a47e8821eeef948ff2443c2e0a77047785e7d0522f4410b4f60a4707021f0efe48fd2443fc217670ff385a5d1922f4410b8b6324707020ce6fa48c30043e9acfe104a487d2411920cc9056485c1c11ce0877047b833dc2bee0c0f04c0824b42e5a17756048642461a8608230f1e98c638123ffe10f9b9dc3c3eaecf114a0867c461a86085506d185f739e230c830502831741aee0d434d08b8c4417b61fdb0b2582d2c3df60cbb05ae82af4197a1e3d069e87c8c2d6e0bdd0f6caa043c6230d4327ae8a7c4a072498f065ba94442d560bab0b258332c3e760bfb05ae82af4197a0bdd2c78694461a8608555f0882d743e7608bb0b258252c17361f9b052d87bec13d60c950fca8d50419c21f8d0ef8b50443e45be1186a182af4197a0bdd0f1e834f43e4616b704fda804412960db70b0d82dec1a0a1f03057c834c594819a1186a185eec3f760c7b0b258252c3e9616ab05cd87bec13d6083b064a93d7453e20ce13e2e940e43be21f8d24c787c8c196ed41185ee9c31b28233d2106418281418ba801105ae82af4197a0d770f1eb204350235005065b720461a864f5d14f8940e4931e0cb705ee8bf034023f0c13440930a300233311065d7ff875fc20c8506508dcc33fc30a331d06858cb5fc3cf610fab73f87dbc21e070bc385d1d3bc2dde10b8282415fbc24f71108bb988414960d4b04658592c16960ccb0bdd857ec1a760abd065e85b743fba2f973bc57f7868682614b04a377786e87a0946cef0e0e04190dede1c7b0a0e04171e17370f478263c2e1e0ae74cf0879d5f3c21f7570407e78656b6228704028243b33c3af610fe8b7d855dc21ef9043295b24450e1f7117d7832c41662374d054797bcc7a424b9f3bcf93e7b5dc382e123adbcb847142092105258792c1a96164b04a582d2c2f560bdb0bdd85e6c2cb609ab042d857ec6e81f2e19112a9384458209f51e6085aacf79e29eac170f1384444a3d215270827d45f5ee4e11b04832f46bc227810b2587bec4a61e4e1b3af960fb49c38b01154d7138671420a4b0f258352c2c96094b05a58226c17b60abb0bdd8576c135639e13c1787dc41a86314d0526833144a41df61bbd89edc471427e9ed7b0f82059ec3160568e063d861002174d05b4a71841a920b490ba487d9c2f6e1f777a2098f543e9a0d437310822ddccc2d1612c6a97974b9aa0cbd0bf085b743fbab6a1108b8292c3c960d4b04658592c12960b4b06658226c15760dbb0afd834ecfc962f97051682adc167a16d90fb187d94148a166133a082263a2c31705048287adc136e16450bf08845c14960d4b04658592c16960ccb0bdd857ec1a760abd4930832f3ccc31fcb0b15adf042c960ccb0b828241414761efb053d87adc136e0abd065e8591524c316dd0fee8be5c156e16d90ae28226471220c58ce30c5dd5a8c29861060b85fbc63568fa10aeb751862fea09970fdf9ed04bcba1ef9064282415b9820c36cc30f21843d2ef441051f72187f54245f531eab988580c21ef97410ad1043fadc061ac6a979756f8241dd2e6a832f42dba1fdd7bd0a3e862c0ac820fbd0c34dc2c6e0cd75b5085f8417621f4d04a18350c3f82211706908292c3c960d4b04658592c12960b4b0665835ac11360abb05e5825ac1b7615fb069d9f92c5f2e0a2d06d682bb415ae0b3d05f485b643bc208630fb187ca41ad209090fb887d9596420a45069c85984c5825aa93bea8302c2c161fe30b098264c2ea60cd305198212c12a6178b0bb896a043f85b6a184ed8576c2c96094b044dbc9043c962116fd50c30043c220911042baf2841ace0c8506508f4841562) (ReplayFast.packedGroup 6 0x178f3b87878dc71423d20c5a4d17d43c6ecf6105ef74d262ffe1fff48a485d94f01ee549067f82e5c2dee081f052f876fc3f4efa8936359b9042f12084947107952617fe1fff0f24962bc104e1627045382a9c174e0a670b338281c3d4e16f50b02aa8832293ee514284bea25ca12d489414482f8db4928e49043b833bd0702170ec724c7ffdcc928649048baa9242d4de6498fff8239d54921e26c324e0e055d020ae755247692619ee085f41c08263b54930c014344ac9243f02b508d924c30043e9a0d435a848239413ca15e50ef282f94188e1617063b87dbc3f3e095f046f836043c5a0b2d044782a7d03121fc168c4ac625131215f504fa87cc41b3e0a05062e9f5bc2fca4f5d281c8f0343d3e498f19168793c125e17456ac4a6e242c9616ab04758296c3df646ef046a8d5043c7a17db0f918252c151a29e4cdc4c5eac3fd6089b0f9d85eec2cf60ae10f0487d9416ba1ecf0b3082a34138a0cbd0f6c857f43fba0db90b6485ba42ba61fe3292e756263be216ab05d58592c199616db05ed87cec2f760bfb05ae9c17c17ba0abcc4c4e6c044962af00d8c4c32c53321d1898fb8ba64413ea46bf06cf7062618ba5f58c0c4fda257512938104fa8367c140a0c5d14f885f94adddf6898f7c834143f5e0c5d500887b3c15c21e9ec344e8a259511fa89cc10afc23751317ff7e44a8a2595129821051b72a27ca12d4894144b820417c6770f0447ad42345131f373b8787d5b05138c8906007f22618021fd15f84b9425a9120be34a44a32261702178141c082a1ba9130bff678465227fe1208e506238585c18ee1f6f0fcf8257c111e0a9f4f84824bc2ff235e14580827d41b3e17e5062e8a7c4781a322cff84ed4252881bf098bff85bddcf219f0985ffb94251e12cf098bfbb4e431e130c010fa6ad42411ca15e50ef28311c2c2e0c770fb78257c11be088f054fb34242e8a35e1458085e442fc225710fe5828ac2c9a164b0fa585aac14b61efb041d8d5043d3dcd098f2782764140a4feada84fea443cee83810647794263e9a0aad0b56b0e030a130c010fa682ffc2ffe1fff05b4a0ec411ca15e50ef287ab4188e16470b0b8245c18ee1f6f067787e7c10be0a5f04af82d7c11be0cdf0b40836043c5a0b2d0b5382f8dc76293b1065082a7d6ce21e9d06aebd7c5ffe2db016a04820a42e8a8c090ef885aac3d56164b04a5835ac1136096b0ef487d942eb20d68c604e2c042f2209f575f8750266bc21f450bc887a7d0012a8090fb282b841a4a90091e909de7b5013089b054d8592c16960d2b04559a10320130d43041187e34a7b2094cc004cf3041a35fff1d1f887dc43e8a17910bf087f2c10560c2b05158592c12960b4b0fa587bec103608ab0b4d82ac43eca54cf12b87afc6105217e112b8820ac151a094b040d879ec2bfa0db8d1f8c5f843f96082b05158592c12961f4b0b5587b6c2d36083b2ebf7d7c6125e08057f38a97c47a42a4f0d2f8c7ebd1de28b0104fa8367c2efa3d3d048187a0c2da21dc5054587f8c19660a790f94b3bc42fc2082b06158252c1696166b0bb585ca43bd1cef1ed7885f831de31df10b5587aac2c96094b0f1585cac165617d1143c8afe41561daf186a187f2c10560c2b05158592c12960b4b0fa5834ac2d561efb0f3d87fec1156083b0ef8a2c04198a09f505fe85f4415620a090f4f825343f1a3a84d278c350dbee217e10fe5820ac1456164b04a587d2c2d5608eb0f7d827ac2d361df1066287d942c4a0c250f9185865a821df718f27859142fc21fcb0415830ac1456164b04a582d2c3e9616ab052d87bec2cd616bb0f3d87fec1156176b0b4d820ec3be217290ef487ea586e216d90f6770dc61a868b0104fa8367c17fa17e50bbe8f4f44ddafe212ab087a7cef3e35414848836343e4608a30b62a7f843eca1fa305bc85b7415621711059aa05c43d3261410b2a8580c122a3908c0b8fb9c41001fe718484a7c047a7a09f506cf7b9c63b92088136258345415a22188db38e7a4413ea15f506cf85f95c8e2092f040285df47a420d43055e832f447a216dd0fee85fa43fd21f290b6489e042c961efb7a388793c13320bdd0bf087c8c14561f632b607d1c62c8a72ad1b1abf884c281e471f4388f484197a23d10bf48f3043cd61f5906b47a1c67a420abd065e88f442fd21fe90fd4820a4d696d7b11af089e043ba20a250b2583384143609bb24e087a2419f22cc52c2075ec63e8a179165d887d9419360a9b04a582d2c103608ab0f5c835e41561cbb185bc859e415621eb9218a87cab27639e5105eb78ec63df20c856e5082f5b0763655d05ff87ffc10aaed514da8adf44104e0c270b138789c114e0ca7055382e9c2f4e086705338599c3cce0a070f53abf453fa29c313a14b0ac43d3a165d14589e6641476163b0f1dae6042c96094b05a587f2c2e5617ab0bdd82cac2f36165b04d58216cbaf61df10fca8ffd4126209a7515882f44192ad2b10f1e87e3411a9d2b1a808882842d8a1e08d158cac441801c2b1860087d343ffee5315f9885eec10f6164b05a5834ac147608ab0bb5826b453d217e90ff4879a43e4e59810b14879041852172706d882ac41a4e09f90b22827d41b4e17d1048487dc4e55a5730df98c2af4197afd310b2587f2c1ad6089b05ed82aec2fd2758b0b1d878ec12960b4b058d826ac2bf66bd779209667521220d3d3260a7c443eca094d04c4877c41a4a0b791ffa7f4c613b60a3b37ce9f0aceb160b6b0bb58252c1696b9810b5d82a6cfc95e5318fa6828b58462164b051d826ec3df6a9315cc0ad8c352630c010fdd821ec14f6094b05a58332c125608ab0bb5858ac2fd21fe90494878a4108217c104d882ac46e9a2bf8db18c350c10aa0abd065e9be74d7ae758b0aee8be5c167a09f505b585dac2ec61f6304a582d2c129a1edb054dafe041319c2318fa6835ac2f761fe9057682af338631f4d06a18292c3c960d4b04658592c12960b4b06658226c17b60abb0bdd8576c1b7615fb069d8a2c4fbe67e5b055e832f45f2e7e4b051682cf42ec6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xa05062e97ee53551a869d464a132417fe17ff0fffb81a4d2e21fa6f034f01a48ae2fa88e034c5ffd7f52d4c9147b6fea617fe17ff0fbf82da47e12e3c8e7d4c2ffc2ffe1fff63d487dfc3f4e7ebd147baa3238f53e4c96914be6a5275283a90b32aa3250992a1a905ffb53242fee0d1f68d464ea617fe1fff05afb53242d4d83a98fffb96a4104e16270f138229c194e0aa705d385e9c10ce0c670503beaa3cb530bff6a648347c2dfee9a8fcd4c2ffc3ffe1dff6a648799bd3530bff50d4b53243bfe17f705afa4aa3a353e1a905b2b8f23c35386a94954686a617fe1fff04138589c3c4e08a7065382a9c2d4e0ba70bd38219c18ce0a670f338281c17c6faa94354c5995c791faa98fffb08a5d5520da6cd54d3d754391eaa9a2b8b4d247e120a050fff87a9c19eac188c954c2ffda99215ff04e38295c17ee091f06af831fc14fe0aff611485afdd452e3c90fd28fc2417b215d905028233c3f9e4571685487f042fbe0cf50bf283174924e498f05ca742a73252e52904a8b3ca414960d4b0b2582d2c2e560bdb04d5902bc1a99cf298600b4ca43be216ab0b2585cac1b621711167582ffc10a216af0bbe9352c3e660c1306ba85f7c2f660c5d5d1474ca618020bff0ae8877441512084104b7835341aea15c5048187f6ce8960b4b0bbe822ac2d5e085106d8794a61362172b04558592c169616ab0fed88c4b32530d4305ff87dc5b452164b05258772c1436962904d8822aca27e0b4b0fed82d341a9a20a106b1835d4fe8216f904b785f7c18baa010cb14c30050c52513f0ae0877830c530c013667836c374535e5750e4768a62e560bdb163c7a8a617fe09375f808581415ea1fd95a50748a617fe1fff0b2bb5324184dc22985ffa3f25a99215ff04e38295c17ee091f06af831fdf05209375f80858143fb2dca1546485bd4e681f829c41485cac1156164b05a587f6c8ae26e8ac414c3005405238a106d8826c418a22cead014c292c1a96164b05a582f6c135615fb22b882ffc9e360b3ec7e4c2ffc3ffe08270b138229c154e0ba704338299c2cce0a0759e487ffc144ebc210b02820e4dcf6dca0d9e4c7f454792083971e4d15c55191a3c986a187ffc124e0a0522b8b4d251d920c650eec85f6410468ac905938349c191adec964e48292c1a96164b05a582f6c13560d4d0626877c393931fff0f5391674924e81c90fe0918c54393177524c7940e303931fff6264994fc134ddec98b95822ac2c960b4b16e09f0831d930d430fffb4d2418ca8ac90646822343e461efb05fd8592c19960bdb05d58353472461df0c564c7ffc169a0bdb0bed87f6c2c96094b05a58292c2d561fab0455b13243f821ea722ce8fccc3be21775355475326187215d5546479326ad7a5f55546471326ce020c00c264c2ffc2ffe1fff0b7f85dfc2baa0c66d464c7d341a860bff0bff87ffda6921f2d0456832b42eba0b230b9182b1c3d8e1f97062b827dc143e1e5f0bdf85bfc2efe0c6705f187924434217bb0b258292d1692) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xba704338299c2cce0a070bec8349db0d21ea6d134c2ffd50d20ad906b282d947e127ebd67d4879d5a9920bd90aff8271c14ae0bf7048f8357c18fe0aff046785f7db0d3) (ReplayFast.packedGroup 0 0x2ffc3ffea869056c8359416ca3f0967d4879d544d208270b138229c154e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 2 ||| neg 32 ||| neg 38 ||| pos 39 ||| neg 43 ||| neg 60 ||| pos 70 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 2 ||| neg 32 ||| neg 38 ||| pos 39 ||| neg 43 ||| neg 60 ||| pos 70 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed313Bank.Shared0.bankLink m extraU0 extraU1 extraU2 extraU3)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 2 ||| neg 32 ||| neg 38 ||| pos 39 ||| neg 43 ||| neg 60 ||| pos 70 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107)) (b2 : f 2 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = false) (b43 : f 43 = true) (b60 : f 60 = true) (b70 : f 70 = false) (b71 : f 71 = true) (b77 : f 77 = true) (b96 : f 96 = true) (b100 : f 100 = false) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [4, 65, 77, 78, 87, 121, 140, 143, 155, 193, 200, 214] := by
    by_contra hno
    have : (pos 2 ||| neg 32 ||| neg 38 ||| pos 39 ||| neg 43 ||| neg 60 ||| pos 70 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 4 : Nat) ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 78 ||| 2 ^ 87 ||| 2 ^ 121 ||| 2 ^ 140 ||| 2 ^ 143 ||| 2 ^ 155 ||| 2 ^ 193 ||| 2 ^ 200 ||| 2 ^ 214).testBit k = false
      have h4 : (2 ^ 4 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h140 : (2 ^ 140 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h143 : (2 ^ 143 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h4, h65, h77, h78, h87, h121, h140, h143, h155, h193, h200, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 4/2=2 by decide, show 4%2=0 by decide] at ek; simp [b2] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 140/2=70 by decide, show 140%2=0 by decide] at ek; simp [b70] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

end Packed313Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed313Bank.L1Proof : Packed313Bank.R0.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := Packed313Bank.L1Data.last (assign p) (Packed313Bank.L1Data.link m extraU0 extraU1 extraU2 extraU3)
  have b2 : assign p 2 = false := by
    rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, true, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : assign p 39 = false := by
    rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b70 : assign p 70 = false := by
    rw [show (70 : Nat) = CertH5.slot 5 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (5, false, false) (by decide)).mp ⟨i, (coord (q i) 5 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b71 : assign p 71 = true := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b100 : assign p 100 = false := by
    rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed313Bank.L1Data.block (assign p) result b2 b32 b38 b39 b43 b60 b70 b71 b77 b96 b100 b107


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 :=
  (Packed313Bank.R0.main Packed313Bank.L0Proof Packed313Bank.L1Proof)

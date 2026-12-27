import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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


namespace Packed34Bank.R0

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(55,true,true),(3,false,true),(59,false,true),(52,false,false),(38,false,true),(7,false,true),(38,true,false),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(55,true,false),(3,false,true),(59,false,true),(52,false,false),(38,false,true),(7,false,true),(38,true,false),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed34Bank.R0


namespace Packed34Bank.R1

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(31,true,true),(55,true,true),(3,false,true),(59,false,true),(52,false,false),(38,false,true),(7,false,true),(38,true,false),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(31,true,false),(55,true,true),(3,false,true),(59,false,true),(52,false,false),(38,false,true),(7,false,true),(38,true,false),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed34Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed34Bank.R1


namespace Packed34Bank.R2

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(31,false,true),(31,true,true),(55,true,true),(3,false,true),(59,false,true),(52,false,false),(38,false,true),(7,false,true),(38,true,false),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(31,false,false),(31,true,true),(55,true,true),(3,false,true),(59,false,true),(52,false,false),(38,false,true),(7,false,true),(38,true,false),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed34Bank.R1.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed34Bank.R2


namespace Packed34Bank.R3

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(35,false,true),(31,false,true),(31,true,true),(55,true,true),(3,false,true),(59,false,true),(52,false,false),(38,false,true),(7,false,true),(38,true,false),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(35,false,false),(31,false,true),(31,true,true),(55,true,true),(3,false,true),(59,false,true),(52,false,false),(38,false,true),(7,false,true),(38,true,false),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed34Bank.R2.H1 := by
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

end Packed34Bank.R3

namespace Packed34Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 13087318147) (leaf 10939850883))) (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 21441080778755)))) (.fork (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 83022322917507) (leaf 91818415939715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 22541129293831)) (.fork (leaf 22541666164743) (.fork (leaf 22541129293829) (leaf 22541666164741)))) (.fork (.fork (leaf 40134925950981) (.fork (leaf 84122371432583) (leaf 92918464454791))) (.fork (leaf 110510650499207) (.fork (leaf 110511187370119) (leaf 110512261111943))))) (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))))) (.fork (.fork (.fork (.fork (leaf 23641312026627) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (.fork (leaf 42332338626565) (leaf 42333143965709))) (.fork (leaf 24740957888517) (.fork (leaf 42334217674757) (leaf 80999653353768227677749252))))) (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 1171471))) (.fork (leaf 17043571204103) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 1187857) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 88520417992845) (leaf 88520417976457)) (.fork (leaf 97316510998665) (.fork (leaf 114909770817677) (leaf 120900256599719085723467916))))) (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))))) (.fork (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 99516071190661) (leaf 117110136316053))) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788))))) (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 118209782210711))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)) (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 48929945346069)))) (.fork (.fork (leaf 48929945346057) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 123318403422882320981606548))))) (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 3959660571)))) (.fork (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 2080595979))) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979)))))) (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 14698143899) (leaf 10403078283)))) (.fork (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))) (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))) (.fork (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 122606218076311) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (leaf 53330676293663)) (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 106113677910169))))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 106113677893785)) (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))))) (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125906229436549) (.fork (leaf 126943852662114104741478532) (leaf 126945623549545180858433668)))) (.fork (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 127005875314855)))) (.fork (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 127005875298439))) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 1384489))))) (.fork (.fork (.fork (leaf 57727112241189) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 128154696997159993552978084) (leaf 90068884532266470469812234))) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))))) (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 59926403964965)) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))) (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61026049810471)))) (.fork (.fork (leaf 61027123585067) (.fork (leaf 61026049810447) (leaf 61027123585063))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 131403384938639) (.fork (leaf 129966536164050399005032590) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033))) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953))))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 106114751783057)) (.fork (leaf 106114751766673) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (leaf 33538661834773) (.fork (leaf 33538661720085) (leaf 93089501971846011145191444)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307680295))))) (.fork (.fork (.fork (leaf 34638307680279) (leaf 34638307581975)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 135802505322663) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 35737953542185)))) (.fork (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 136902151184567) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 136902151184553)) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))))) (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372703)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 134804600693310393056346270) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736))))) (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201))) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))))) (.fork (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))))) (.fork (.fork (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 118211393167559)))) (.fork (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127008023044231))) (.fork (leaf 1646665) (.fork (leaf 99135754491495030974873608) (leaf 110514274869385))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128106595147913) (leaf 128106595131529)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)))) (.fork (.fork (leaf 1679437) (.fork (leaf 51132458639373) (leaf 59929625468941))) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))))) (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 113813078204559) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))) (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 62128917192781)))))) (.fork (.fork (.fork (.fork (leaf 62128917192777) (leaf 62128917192721)) (.fork (leaf 114912858317001) (.fork (leaf 114912858316945) (leaf 114912858284177)))) (.fork (.fork (leaf 114912724066449) (.fork (leaf 102158438020456222074355730) (leaf 1744981))) (.fork (leaf 102762974726246480931749908) (.fork (leaf 134705007206611) (leaf 134704470319301))))) (.fork (.fork (.fork (leaf 134704470319253) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 135804116164807) (leaf 118211661586583))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 53332287332425) (leaf 66526963769429)))) (.fork (.fork (leaf 53332287332377) (.fork (leaf 66526963769417) (leaf 66526963769369))) (.fork (leaf 103972048106303450790821912) (.fork (leaf 119311441764553) (leaf 136903762043093))))) (.fork (.fork (.fork (leaf 136903762043081) (leaf 136903762043033)) (.fork (leaf 136903762026697) (.fork (leaf 136903762026649) (leaf 136903761928345)))) (.fork (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))))) (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741)))) (.fork (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324))) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661))))) (.fork (.fork (.fork (leaf 139103053652125) (leaf 143871470702081848601313436)) (.fork (leaf 1826911) (.fork (leaf 69825498701855) (leaf 105785658223678075989245982)))) (.fork (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699579551))) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690018385))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))) (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7718346851) (.fork (leaf 6778806307) (leaf 7718363235))))) (.fork (.fork (.fork (leaf 6913024035) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 16309330147)))) (.fork (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 16309346531))) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309313731)))))) (.fork (.fork (.fork (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520101) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 128108474425509) (.fork (leaf 130307497681093) (leaf 1892455))))) (.fork (.fork (.fork (leaf 61029942616163) (leaf 65428391780451)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 131407143526567) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243881))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227497)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 108807751456828358694338600)))) (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 128108474212521) (leaf 136904835670185)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989)))) (.fork (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 139104127590573)))))) (.fork (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 1957999)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574767))) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 131407143362735))))) (.fork (.fork (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)) (.fork (leaf 1974385) (.fork (leaf 62129856913489) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 112434676557187077582389332))) (.fork (leaf 112434676557187077582389300) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 113039213253971786519593046))) (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))))) (.fork (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 136905775554745))))) (.fork (.fork (.fork (leaf 141303956300009) (leaf 136905775456441)) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8389615731) (leaf 8389615675)) (.fork (leaf 8523833459) (.fork (leaf 8523833403) (leaf 8255332443)))) (.fork (.fork (leaf 8255332411) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (leaf 16846315707) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))) (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189)))) (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245789) (leaf 139105067180253))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))))) (.fork (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 141304358969537))))) (.fork (.fork (.fork (leaf 141304224751809) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345)))) (.fork (.fork (leaf 4292881) (.fork (leaf 4342033) (leaf 4227349))) (.fork (leaf 4243733) (.fork (leaf 4276501) (leaf 4210967))))) (.fork (.fork (.fork (leaf 4260119) (leaf 4276503)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))))) (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4276519))))) (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))) (.fork (leaf 4243757) (.fork (leaf 4210991) (leaf 4260143))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4276533) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4227389) (leaf 4243773))))) (.fork (.fork (.fork (leaf 4292925) (leaf 4211007)) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4243781))) (.fork (leaf 4276549) (.fork (leaf 4276553) (leaf 4211019)))))) (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 4243789)) (.fork (leaf 4292941) (.fork (leaf 4211027) (leaf 4243797)))) (.fork (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4227421))) (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4211039))))) (.fork (.fork (.fork (leaf 4260191) (leaf 4292959)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227433) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207)))) (.fork (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445))))) (.fork (.fork (.fork (leaf 4243829) (leaf 4276597)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))))) (.fork (.fork (.fork (.fork (leaf 4358523) (leaf 4243837)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (.fork (leaf 4424085) (leaf 4440469))) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456857) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4440477))) (.fork (leaf 4489629) (.fork (leaf 4522397) (leaf 4407711))))) (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4456873)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029)))))) (.fork (.fork (.fork (.fork (leaf 4555181) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4473269) (.fork (leaf 4555189) (leaf 4407735))))) (.fork (.fork (.fork (leaf 4456887) (leaf 4555191)) (.fork (leaf 4424125) (.fork (leaf 4407743) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4424137))) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4538829))) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679))))) (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4538837) (leaf 4407767)))) (.fork (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4538839))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407779)))))) (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4407783)))) (.fork (.fork (leaf 4456935) (.fork (leaf 4424173) (leaf 4407791))) (.fork (leaf 4456943) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4522493))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))))) (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 1531915)))))) (.fork (.fork (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 745483))) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187))))) (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 10200743955)))) (.fork (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11275493416) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11678146606) (leaf 12080021523)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))) (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 745491))) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 942099)))))) (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))))) (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 112160387203096) (leaf 10201292824)))) (.fork (.fork (leaf 14698086424) (.fork (leaf 10201489432) (leaf 16308699160))) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11544059948)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))))) (.fork (.fork (.fork (leaf 1335363) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))))) (.fork (.fork (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520)))) (.fork (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (leaf 112161460944936) (.fork (leaf 11275034664) (leaf 14698217512))))) (.fork (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 112161729380396) (leaf 11543470124))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698250284) (leaf 11543666732)) (.fork (leaf 16308863020) (.fork (leaf 98967723868206) (leaf 100067235512366)))) (.fork (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (leaf 112161863598126) (.fork (leaf 11677884462) (leaf 16308879406))))) (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 112162266251316) (.fork (leaf 12080341044) (leaf 14698315828))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630)))))) (.fork (.fork (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 112162400469046) (leaf 12214558774)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))))) (.fork (.fork (.fork (leaf 1597627) (leaf 13691740236)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 745539) (leaf 1794115)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))) (.fork (.fork (leaf 13690953804) (leaf 14698512460)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 1990747))))) (.fork (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 38924746820) (.fork (leaf 39058980934) (leaf 39327498320)))) (.fork (.fork (leaf 39864483934) (.fork (leaf 39998783592) (leaf 40401535092))) (.fork (leaf 40535769206) (.fork (leaf 5702213) (leaf 47518786119)))))) (.fork (.fork (.fork (.fork (leaf 5882565) (leaf 48995361355)) (.fork (leaf 6062811) (.fork (leaf 6144741) (leaf 6226671)))) (.fork (.fork (leaf 6308601) (.fork (leaf 51814277715) (leaf 52485448277))) (.fork (leaf 6406917) (.fork (leaf 6488847) (leaf 6570777))))) (.fork (.fork (.fork (leaf 54633194075) (leaf 6677085)) (.fork (leaf 1275109379) (.fork (leaf 2348851203) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 9060786307) (leaf 9866141827))) (.fork (leaf 1089541) (.fork (leaf 20341569134595) (leaf 11545744547843))))))) (.fork (.fork (.fork (.fork (.fork (leaf 37934560485379) (leaf 77524764762243)) (.fork (leaf 108311090339971) (.fork (leaf 90719709601923) (leaf 108312969388163)))) (.fork (.fork (leaf 12644987756547) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 109410601984131))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 91819355463811)) (.fork (leaf 109412615250051) (.fork (leaf 40133315338247) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (.fork (leaf 40133852209157) (leaf 40134926082057))) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760533807327459983364) (leaf 92919001325703)))))) (.fork (.fork (.fork (.fork (leaf 92919001325701) (leaf 118482109776551452418818180)) (.fork (leaf 41233498071043) (.fork (leaf 15944059559941) (leaf 24740152582149)))) (.fork (.fork (leaf 24740957921293) (.fork (leaf 42334217805837) (leaf 81000834017453136398098442))) (.fork (leaf 81000834017453136196747268) (.fork (leaf 112711552835717) (leaf 112711552966797))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 81605370723245044590043146)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 113809185431687) (leaf 96217938927759)))) (.fork (.fork (leaf 113810124955783) (.fork (leaf 113811198828687) (leaf 82209907429036952849072140))) (.fork (leaf 88520417992841) (.fork (leaf 114908697043081) (leaf 45631544647683)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 83418980840614172431630340)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 117108257235077)))) (.fork (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546404981246148614) (leaf 118207768879239))) (.fork (leaf 100615985488007) (.fork (leaf 48929945329673) (leaf 84628054144109948558278664))))) (.fork (.fork (.fork (leaf 88520954929289) (leaf 1946378259)) (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179)))) (.fork (.fork (leaf 6107127827) (.fork (leaf 14698373275) (leaf 15944730714125))) (.fork (leaf 121506572230805) (.fork (leaf 34636696870927) (leaf 122606352326811)))))) (.fork (.fork (.fork (.fork (leaf 53330676293649) (leaf 21442960056323)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 128104984289417)))) (.fork (.fork (leaf 33538124849165) (.fork (leaf 59927477723149) (leaf 130304812884139))) (.fork (leaf 91277957943849737030778894) (.fork (leaf 129968307114532419996565670) (leaf 62126769446929))))) (.fork (.fork (.fork (leaf 106114751783081) (leaf 106114751766697)) (.fork (leaf 106114751733905) (.fork (leaf 64324987297813) (leaf 99517816152213)))) (.fork (.fork (leaf 134702859460773) (.fork (leaf 30239992635415) (leaf 93696104730989123407757334))) (.fork (leaf 135801968418967) (.fork (leaf 94300641405253634983526424) (leaf 106115288719513))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115288604825) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 106115691372719) (leaf 140200686117023)))) (.fork (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 4362575929))) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))) (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115941660810297348) (leaf 125908377247941)))))) (.fork (.fork (.fork (.fork (leaf 125908377182341) (leaf 136617030250594996665729156)) (.fork (leaf 1630279) (.fork (leaf 56629748359175) (leaf 98531217821735768159698950)))) (.fork (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 48933166964805))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754527527676485877768))))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 59929625468997)) (.fork (leaf 59928551661581) (.fork (leaf 130305886871749) (leaf 139035177109791426989342860)))) (.fork (.fork (leaf 131405532684431) (.fork (leaf 139639713815582235803861134) (leaf 51132995510293))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 53332287234073)) (.fork (leaf 119311441764505) (.fork (leaf 53332555767885) (leaf 140202699514015)))) (.fork (.fork (leaf 53332690051105) (leaf 53332690018337)) (.fork (leaf 106390194929471084095537232) (.fork (leaf 6778806339) (leaf 6913024067))))) (.fork (.fork (.fork (leaf 6644326435) (leaf 15504023779)) (.fork (leaf 59930162520133) (.fork (leaf 64328209031237) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 130307497681061))) (.fork (leaf 134705544192165) (.fork (leaf 146289027247455171178430628) (leaf 65427989127267)))))) (.fork (.fork (.fork (.fork (leaf 57731273482279) (leaf 61029808365639)) (.fork (leaf 65427854876743) (.fork (leaf 131407277777123) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643271) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (leaf 127008828350631) (.fork (leaf 62129454243913) (leaf 62129454227529))))) (.fork (.fork (.fork (leaf 147497805479605312215908520) (leaf 139104127590605)) (.fork (leaf 62129856946281) (.fork (leaf 62129856913457) (leaf 62129722695761)))) (.fork (.fork (leaf 111225898279995991999184976) (.fork (leaf 68727329300565) (leaf 68727329300533))) (.fork (leaf 68727329169461) (.fork (leaf 112434676557187077582258228) (leaf 112434528969722038816768052))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826975162423) (leaf 113039213253971786519461942)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 141303956283625) (leaf 8389615707)))) (.fork (.fork (leaf 8523833435) (.fork (leaf 8255135803) (leaf 16980599027))) (.fork (leaf 16846315739) (.fork (leaf 4210951) (leaf 4276489))))) (.fork (.fork (.fork (leaf 4292877) (leaf 4260113)) (.fork (leaf 4309265) (.fork (leaf 4292893) (leaf 4358441)))) (.fork (.fork (leaf 4243755) (.fork (leaf 4292909) (leaf 4292911))) (.fork (leaf 4276537) (.fork (leaf 4292927) (leaf 4358465)))))) (.fork (.fork (.fork (.fork (leaf 4227397) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4276551) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4243787) (.fork (leaf 4309323) (leaf 4227405))))) (.fork (.fork (.fork (leaf 4276563) (leaf 4227413)) (.fork (leaf 4276565) (.fork (leaf 4325725) (leaf 4325727)))) (.fork (.fork (leaf 4342113) (.fork (leaf 4243813) (leaf 4276585))) (.fork (leaf 4292973) (.fork (leaf 4309357) (leaf 4309359)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276599) (leaf 4227453)) (.fork (leaf 4292989) (.fork (leaf 4424073) (leaf 4506001)))) (.fork (.fork (leaf 4538769) (.fork (leaf 4522393) (leaf 4424093))) (.fork (leaf 4456863) (.fork (leaf 4522399) (leaf 4424105))))) (.fork (.fork (.fork (leaf 4440491) (leaf 4506027)) (.fork (leaf 4489647) (.fork (leaf 4506031) (leaf 4555183)))) (.fork (.fork (leaf 4473271) (.fork (leaf 4522433) (leaf 4424133))) (.fork (leaf 4440517) (.fork (leaf 4440523) (leaf 4538831)))))) (.fork (.fork (.fork (.fork (leaf 4424165) (leaf 4440549)) (.fork (leaf 4424169) (.fork (leaf 4456937) (leaf 4506089)))) (.fork (.fork (leaf 4522491) (.fork (leaf 483339) (leaf 548875))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 11677319187))))) (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 1794067) (.fork (leaf 109961363914776) (leaf 11543085091)))) (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 109962437656616))) (.fork (leaf 109962706092076) (.fork (leaf 11677425710) (leaf 109962840309806))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677687854) (leaf 14698266670)) (.fork (leaf 109963242962996) (.fork (leaf 109963377180726) (leaf 13422362683)))) (.fork (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 942139))) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 942147))))) (.fork (.fork (.fork (leaf 112163608428616) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 942171) (.fork (leaf 37850546188) (leaf 39193231434))) (.fork (leaf 40133034092) (.fork (leaf 5046837) (leaf 5128809)))))) (.fork (.fork (.fork (.fork (leaf 5210739) (leaf 5292669)) (.fork (leaf 5374599) (.fork (leaf 5456529) (leaf 5538459)))) (.fork (.fork (leaf 5620389) (.fork (leaf 5702319) (leaf 46847615557))) (.fork (leaf 5784249) (.fork (leaf 5800635) (leaf 5866179))))) (.fork (.fork (.fork (leaf 48189956681) (leaf 48861127243)) (.fork (leaf 6046425) (.fork (leaf 6128355) (leaf 6210285)))) (.fork (.fork (leaf 51680043603) (.fork (leaf 6390531) (leaf 53156618839))) (.fork (leaf 192) (.fork (leaf 64) (leaf 112))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 15] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 63, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.holeEC 9 (by decide)), ⟨(sz.holeEC 10 (by decide)), (sz.holeEC 12 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 16 (by decide)), ⟨(sz.holeEC 17 (by decide)), (sz.holeEC 20 (by decide))⟩⟩, ⟨(sz.holeEC 21 (by decide)), ⟨(sz.scStep1C 9 (by decide)), (sz.scIncC 10 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 11 1 (by decide)), (sz.scIncC 12 2 (by decide))⟩, ⟨(sz.scPropC 13 2 (by decide)), ⟨(sz.scPropC 14 2 (by decide)), (sz.scPropC 15 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 16 2 (by decide)), ⟨(sz.scIncC 16 3 (by decide)), (sz.scIncC 17 3 (by decide))⟩⟩, ⟨(sz.scPropC 17 3 (by decide)), ⟨(sz.scPropC 18 3 (by decide)), (sz.scPropC 19 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 20 4 (by decide)), (sz.scCapC 21 (by decide))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 15, 3] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 3 (by decide))), (sz.lift (by decide) (m.bitC 46 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 3 (by decide))), (sz.lift (by decide) (m.bitC 54 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.holeEC 1 (by decide)), (sz.holeEC 11 (by decide))⟩⟩, ⟨(sz.holeEC 18 (by decide)), ⟨(sz.scStep1C 1 (by decide)), (sz.scPropC 2 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 3 0 (by decide)), (sz.scPropC 4 0 (by decide))⟩, ⟨(sz.scPropC 5 0 (by decide)), ⟨(sz.scPropC 6 0 (by decide)), (sz.scPropC 7 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 8 0 (by decide)), ⟨(sz.scPropC 9 0 (by decide)), (sz.scIncC 9 1 (by decide))⟩⟩, ⟨(sz.scPropC 10 0 (by decide)), ⟨(sz.scPropC 10 1 (by decide)), (sz.scPropC 11 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 11 1 (by decide)), (sz.scIncC 12 1 (by decide))⟩, ⟨(sz.scPropC 13 1 (by decide)), ⟨(sz.scPropC 14 1 (by decide)), (sz.scPropC 15 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 16 2 (by decide)), ⟨(sz.scPropC 17 2 (by decide)), (sz.scIncC 18 3 (by decide))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed34Bank.Shared0


namespace Packed34Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1318031a1e8d07460346c3518151a028c1c8dc1918091a088c008d87c303c340e18361bc1618061a1d0d06860286c1218021a1e0c0e0dc0c18141a020c1c0d8303010341018001be1ff40ff503fa86fd02fd603f41df506fa02fae09f401f50f7a077ac0de835ea0af402f5e1cf40cf5027a823d003d61f740f7503ba0dbae0b7403750eba06bac0ae812ea01741e75f839d019d434ea0a740275871d031d408e810eb801d07ed41f680f6b0dda05da80ed076d7836d016d4136a01b41eb583ad01ad43568156b80ad072d41968096b045a005a87cd03cd7c0e68366a0b35019a0e9ac1a680a6a09340135c3c681c6a06341a35828d008d43868186bc0868106a00350fea07eac0fa837aa0bd403d5c3ba81baa05d409d5807507b541da80dabf86b502b5405aa1cd40cd581350235401a83eab83d501d5436a816ab01aa0eaa8355015578255005543caa0e54065586950295404a838ab83150115410a800ab0fca07ca81e506e57c1728072a1d9506ca02cac1328032a1e940e95c0d28352a0a9402958725032540928112bc01283e2a0f15038a0d8ac1628062a1d140d15c0a28122a01141e158385018541428042bf0e0a060a810541028002b0ff207f281f906f9705f201f287790379605e409e500f20f72f0772037286b9415c805cb0e72067281390239700720fb283d901d961b640b6501b20eb2f83590159412ca01641e6583990199434c814cb80990719418c808cb0432003287e903e9781e906e941748074b0ed206d281690269700d20f5283a901a961aa40aa501520e52ff065202528229401483e4b0792039286c902c9701920e92834901496092401250f120712f03120d12828940448384b061202128209000970fe207e281f106f160bc403c50ee206e2f817102714038a1ec40ec581b106b141588058b8731033140988118b00620fa283d101d1786d102d14068a1d440d4581510251402883c8b8391019143488148b01220e22831101117e084400450fc283e101e161b840b8501c20ec2e0d84058504c200c2c3d081d0a06841a85e0a8402850e42832101216088400850f820782e07041b0505820182c3a081a0a05040905f00820f02838140c08140b01020e028301010170402000287fe03fe607f81bf905fc01fcf0efc06fc817e413f003f30f7c077c81be06be7057c017c873e033e604f808f9007c0fbcfe0f7807790dbc82de00de61d780d7902bc04bce01781e79073c033cc34f014f202781c79e0c780479043c801e07ee60fb807b90ddc05dce03b81db906dc02dcc137003721eb80eb9f035c0d5c82ae405703973065c025c822e002e70f9c079c81ce06ce60b3803390e9c069cf029c049c804e43c701c73031c0d1c828e008e70e1c061c810e020e600381fd907ec03ecfc37b017b203d90eec06ecc0bb013b201d81ed9c1db00db21ad80ad980b60736419b009b3c11b001b21f5907ac03acc36b016b203581d59c1ab00ab2095801598796039640cb034b3e0a5802590e2c831601166085800590fcc07cce07981b9905cc01ccc3b301b3205980999e01981e99074c034cc3530153202981c99c193009320898009987c603c640e303633fe0b1803190e8c834601466091801190f0c070ce06180a19010c0e0cc1830083208180019e1fe80fe903f486fa02fa603e81de906f402f4e09e801e90f740774c0dd035d20ae802e9f0e740674813a411d001d30fb407b481da06da705b401b4875a035a60568096900b40f34f07340334869a414d004d30e340634811a021a700340fd483ea01ea61ba80ba901d40ed4fc1b500b5209a900d40f54c1d500d521aa80aa9c055039520ca804a9822a002a43e501e53c0e5036520b2901940e94c1a500a5209280129c3c501c5206281a29828a008a438501853e04280829001487f203f2607c81bc905e401e4e1dc80dc902e404e4c03903d920ec806c9e1ac80ac9016487320332604c808c900640fa4e0f4807490da405a4c06903a920d480549fc129002921e4907240324c3490149202481c49c189008920848004987e203e240f103713c171007121d8906c402c4c131003121e880e89c0d1035120a88028987220322409101113e00881f09078481c206c260b0803090e840684e0508090900840f04c1c100c120a080209e1c080c0902048202000261ff00ff103f80df8e0bf003f10ef806f8c0be013e201f01ef1f83bc01bc435e20af002f1873c033c409e011e3803c07dc41ee00ee30db805b880dc075c7835c015c412e201701e71839c019c434e014e3809c071c418e008e30438003887ec03ec7c0f6037620bb101d80ed8c1b600b6209b001b1c3d601d6206b01ab182ac00ac439601963c0960116200b01f3183cc01cc43660166380cc074c41a600a6304980098878c038c7f818c068c4146202301c31830c010c41060006387f403f440fa037a305e801e887740374781740274403a21ed00ed181b406b4415a005a387340334409a011a300680fa883d401d47c36a016a203510ea806a8c0aa012a201501e51c1ca00ca21a500a5180940714418a008a3c10a000a21f9107c803c8c3720172203901d91c1b200b220990019187a403a440d203523f0548014887244192009230448004887c403c4703880d8882c400c461d100d1102880488f00880f08838440c20142301080e088304010470408000887f803f8607e01be105f001f0f8778037840bc209e001e187b803b840dc035c382b800b8439c019c302700470803807d8783d801d8436c016c301b00eb083580158704b000b087980398606601a6105300130fe1c600c6102308218001861fa00fa103d00dd0e0ba003a10ed006d0c0b40134201a01ea1e0ea006a10d5082a800a861ca00ca102500450e00a01f2107900390c3640164203201d21f069002908248402403c43071003108288008870e10061081080208600201fc107e003e0f0de005e080f043b801b8302e004e0807007b070760036086b002b0602c01cc106600260fc118001821f4107a003a0c3680168203401d41c1a800a82094001418790039040c803483c148004821c4106200220c108000821f800f81c0f0037020b8003818760036040b001303e01801e81074081a006a060a8002810e400640e0480088100400f80c1e000e021b000b01e03001d0106800280c120002021e000e01c0c00140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23409f64c2bac126617ab17a449b262f1a084c9d64cf28412352ac984098386c1236093305998216c12b60a5306494a3261612081304328319412a92f498fc6834b26e93080104fa827042fe92b4986ce82c9c1d4e0ddd0bda836f26a93179906cc82a52729308a306f14a52613e217cc98a4c2d343fc6323105e34b92618260f5b076d8236c13b61fa705b38264c5c822b089a24c3cec197608db0fed8259c1cce3f8997208378a5f13080105ec83b641c4217a106c04ce2641a20bd919e8820641bc93589906882f624b130f11045c4e6261b3a0abb04dd82eec11b609db0fed87e9c114e0f6719044ca26133a095d04be82bac126617ea9244c5ed410c60b7505e6829341dc53f0984198264a5e130915067c4dc261646094c9384c248c3f4e1fe29584c248c3fc533098bd18264a46130b2713788236c14661fa70bf14e4261ece1fdb05dd4c42618260abb05dd8236c3fb61fa707b38a3c41dc5320986ee8b9047ee13c0984da83772581334d11a04c83447b212409846d8209a7013099d040987fac1c3609430bee8f7c26fe3086306ee49fc62f6a0ddc9df8c264c5c820ba30bf148fc611b609669ef8c7e4c14052df186008304c1eb6082704b38230413261fb5057885e8c2f9926f1860982c9c114e08db04ed87e9c16ce2e4104c985e8c2fc528f184918264a61e31fe31078c2c8c1bb93f71843185f8a5ee30aed06a94ddc610d60b6b1ab84edc612360b1b0599832cc18d60ceb1ab8c33b41939257186d18258a72e30b0707838236c15b60e8706b38a5026ce30e1b1dd8824cc7fa12a71846d82c1a64e30e83044a823e278e30f090bc883644167e0f5f05644a1c610260e1b1dd8824cc16da085b064949ec641c20a9c9dd8c386c16360933065982fcc19d620e1074e496c61eda2f509cd8c28d45dc209e310d8ca8c415753eb1872a8838455620d429358c3bc43f893ab18499833ca556339c105f94cac649820a9c9158c204c3f16094b042d87f6419260e8305bc4c2c61db617db04ed87f6c6a613731856d8309a4e630f5b076d85f6c11b609db0fed87e9c6a630b6705538367418263f4117208218c2f461fe306ee8388c13252a31846d87e9a64630adb0433488c61612081305b683db449a124318ffe8324a70630ee5079c4a0c616120e9d1018c372412113fd185848204c17e6085b10f08312257a32f51054e4cf46133a081304528b8441266098b05158386c17b20dd905a18350c107a08bd0401834e412ba095504f583b4c70a134d185168e54249a30c4906498302c1d660e5a9068c8b0410013f5187a282c125ea30b09040982fcc10b63e1106244cd4610020ea106d0836025aa30adb07c34d54611b60d4692a8cfa045dc1395185848204c1c660f330499822cc16d61ff3052d8a4441d3a0a9d10888312258a317a9043482b2248a30ed304aa4e14611660a5b06494c14615a60c929028c31241e62090897c8c2b6c117537918400828b412120e090658829c41b013d9185b5824cc15d632a116484e64616d60ceb18c8c24cc19660aeb042d82c6c4ac126918704834a415392a91860083d8414c208c09e48c2ec41a112c9184ce823ac19d608b3065982e2c163623109f88c267418e60a73045983acc17160f1b1188c376417b20b4306a1822f47223083d04ae4a446145a0d6d074e4844612da3e118ff68324a5c23080104ce838cc15d6085b12b08346c11660b8b05ec8376417d217e906c0880463f32095c9ff0c2dac19d60933065982bac10b60b1b11f0cca844ac13de18bc8824141b720bb905f28326253c30c4906988242243c308ed06494fb86176a0d0c9770c3c243f520c6905644eb862f720ed506dc4cb86133a0813054183a0c69c3095d0649827ac11660a5a9870c39b4193920e18584826a41b520c489bb0c2fcc3fe60c0b0499822cc1d660e1b04f58396c4ac3099d040982d0c1a8617fd04018b98612ba0c830649499861e52081c9d30c2d0c17b23261868d8898611660b8a9e30c24cc13160bd89a30c3c845201246187b2837a412aa0a2b0495824cc11660aeb05c58ca841db12ba194508346a67430b090525828ac1e720955041c8345418960c4906598202a7d433d8105154ba8612660b330fc58392c55430839059c4ca86133a1fbd16e04f28616660eaa9650c312410a20d809250c930415d538a18bf2830a2514308b305cd4c286199a0f4c9050c22cc11d53f21876c8388417b13721840a82ee24e43093304a5833e2564308db05c34cc8618020f3b045d832ec11b60adb0fed83d6c1c0e0e6704608378c1b620dd507224e8862fb62a218fed82a9c7a01222186008b8041e112c2186098b9043fc617e307118c0863f4609929010c2004133a179905cc825741b022bc185f58cf061d660ab291e0c276c16ce2e4096e0c31f412b935c19e208362a4b830f7105644e70612660e1a94e0c2004175209550515824ac126608b3071982e2c1bb222c184d082e841b012cc18601889044a0124c1849982daa71830b3306a54a3061a560b431060c32cc16353f4187ad83b6c11b609db0fd382d9c66832e410bf148d065c821fe29ea0c24cc16660b6b04b582074153929419720838d262830b1b10a0c255419660d2a9720c304c14660c3304c94e9061592320104534c9065882096a9120cb60419713c4185998392a58830b3307754d10613b608a69220c3c2410760c3b046d82b6c15760afb0564820541d713b818bed87f6c154d33818500832424703095d1ec0c24cc15d52d81872582ccc12352581878482aec17f60ac906ca83be27d0308db055d4ba061b3a0afd07be8377275030e1b06a14aa06133a17bd043e8257279030b09040982eb42f5a0c9c9c40c267412ba08bd04ec83764164a0a189b80c2c2410260f1304498312266030d9d071e822627a030d9d047e835f41bb9250184468300c168529018646839f414e92101867e82df41bb92e0184c882e444c0308c11d00c2b241db6320184ed826ea44030b09063782dbc18913401840082c241c660bf306c085f7c1891) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27d584998306c13052bd59eea83c2a67ab0ced06358f756166636b896eac33d44a022969050c4e75610020b0904ce8204c1c36091b068d82c6c12660b330459832cc1c660b7305f98322c3f160b4b041582bac1d36085b04b98382c1e160acb0595831ac19360ef305c5822ac3f560b9b067582f641bb23c8104b4827a415323da519b282b844f8a39e51f8a83d0c13ae0af7041783b7c1c7e0abf042e8384c191e3895044483c541a2a0f2904948de4419da1fef042c8317c153a0c09067a8381418420a01075287f3413620c8506f48298c62d1389585848312457920dc919d24fc5610020b0904ce8204c19263fd10476825b41e520929054e8d85418120dc1188ac26c41b02081910084b85673ca361584008267410260c9317088ff4411da179304b687e4c1e2a0d1505828aae467ca0b9d051e821641e420a7517224cf96133a095d146c82af4197a0a7515024e79610020b09064e83ca418922bc906c0837041d8208289572c20041ea20b5107608d76259cb0c010784829a43f420961046083d6c1db608db04ed83cec137625c106844cd9610020b0904ce8204c190209e105f38285c18ae0ad707008340419120d8906498d52412ba17e9041e82064187a0f17156483a5c12da0be504d88ce943fce09a51fac4ee9612ce08671fc44ce9618120cc506b84f69610020b0904ce8204c1a260a1306698274c192a0895058a83274153a1fcd057089f14704a09e106f085f8417ce0a170bcb8315c1eae0ed707008340419121fe706cb8325c10b20a2d05ce833b41c0a0a630752833d459820f17050c83214475208db067d8369c3f4e0c611ccc8e88470d1382584ce820e4738a095d055e87e64718a3dc493e2c200416120bd10be88302417ad3dc58584831246a8a0dc91c2c4e71610020b0904ce82e74147a0c3d042c8258c16020f2106908312452020d6d06e4830241a5938c5840082c24105a0e2d053a8208c17820d81055a82f443fa20af5166082e1414313545840082c241b020c490ff4835b414462a049722ccbe455920a9504b68fbe466713245840082c24133a09691ec882574193a0aeb0775827ac17d60f6d049982ccc11660eb304c582f2c14560d0b0ff982acc1bb20955062489ca41b0209210690822a24d0b080104ce8386c1a360933045982bac1716095d04b482f62510b0b0904ce82ff416860e1b048d8346c163609330599822cc19660cab0be583aac17160d2b07ba82f6412aa0a3d040c82fd417920de49502c258c1a593205853d833ec19321fb89602c2004133a081304ae837f418320a3d040c830f416860d81058d82e641e420cb31480834ac12aa0c5304f28eec4156226c91f7cc95c41a592ef98409824ac1a360955042982d0a65f3099d040982bac10b60c9314648dc641256083d045982e2c17b12f7984ce88e046271277984998216a76f3099d04098f6447902387904ae82ff416863719070d8246c1a3609330599822cc1956085b075582e2c1eea0c9305ec82db4147a09f49c3cc204c15d609eb0499822cc14560e1b052d8a32448620b4299dcc3d0c13ae0edf071f82afc635125b985ec82ce4171608390459829e41a360d429b5cc286c1b16091b1d6c4aae610020973056588b6279730de907b28361269730a35046a8a6a415760ebb04dd8236c15b609db0fd383c1c100e3d38999cc2c244bb229389e9cc298c3f8a0de3045183c1272730ebd06ee4a4e61e520a9c989cc262c14561feb070d82f6412aa0b43069c8280a64730d9d079d832ec11b61fdb05938259c1cce2e410bf18b08418c60ddc9becc2fcc7a8217f29decc3c8c1bb92bd9849882ec4170a0c9e9eeccbaa41bb92dd984cc8f9626bb3092106c04976616d608eb0675824cc11660cb3060d82e2c16363ad986ec8350c12f20982916cc3614170a0dc107584d36612660e32926cc2ca4193938d9876d8230251b3080105e08286241b30e6b040e4fd66176208a306a28281c11b60f5b15484cd661b160b8b0599822cc2f96092b16144e566176208a306788298c44513e599394836025cb33b1905644d9661c560d2b0599832cc10360b1b050182d0a58b31fc904aa4d1661d0a0de4922cc34841b01385986b88302250b30e0717c88342240b33f2104004fe6648523d0097ccc25843f4208c093ccc82841de53b9986b082184118133998512836943f1e0b3104c24d6661592390904c94e66655320c0094ccc304c1eb60edb046d8276c3f4e0b67198483b8a55330b6106308230245330d25040082c24133a0d6907b48393c1d9e0c49068a839c41589371994648ca8451813b19853183a541de20c24918cc2c9c4de208db051989c224a33240905c34e4661e120abb04bd82c1c104e0ac90778830942f9a17b50fda82d6244330f09066a826541d2a310905644e06618020f0906ce8304c7ed21fa704338236c15b60abb0ffd82c1c164e096704f38381c15922e41041983bc413260c250fe28248c12b20e5907828377411821fe5058c87ec41a8938e9855d82b2251d30b9904b88371241d30e7104e24fda61b3a0be30bf18248c16462e4113788359c1bba0adb0bda82564134e0dbc94b4c321462d308ef11d48236c19f60da70fd38e1a47a020f27065382b6c17b60f0706038b6a270d30c01062189cc417c617e304608248c16460dd5074882c0c3f7123a98ffd82c1c5b530f050be24d6a6180208e107308230253532c5107844c6a6552221a98bed8a88475512ea986098399c1ece3bf09d54ccaa41b392aa9848883d4265530f5b0bed8b9247e8208db0fed830cc17461fa705538c3c27e532a910bed8a8844e61272985f487fa41bc92b29871283d9412a9232986ce83d6c1db617db046d8276c3fb61fa705b382a9c5c8234290bf18b9243fc60ba31078488a668920d089e14ca9c43f4d2c2986f2825526853210106ce490a618260b2704538236c13b61fa705b38b904479209929de4c298c1bc52bc985cc82664152923c98bd18378a7b933ac90bfa4b7262f4a0c8e9ae4c3cec197608db0fed8259c1cce) (ReplayFast.packedGroup 6 0x89c9ee1ccb0c174a23289ae1c255413a6081c9ce1c2b84121d29c386ce8304c1dba09dd07618270c1b860ef71fa18b30a65873b99060048b0e1d1a3b429e61c2ed416e92cc385f187e9c498708db07ad8e66251870ee105d74c30e12a232cc9061c2b84151d3f438fea8cd0a5e870e091418834a418913b4385da8ad0e1d6a0b7499a1c5e941d4a0ee30fd38236c1a76082714a1c3004176a0ecd05e68287411420df09321c220c1a193a4397cc8300254870edb11e08a10a44872b8306ce4f10e182617e30ff185e8c1a4609929421c36741eb617db046d87f6c3f4e0aa714fe87f8a570717e30ff18218c77b13d838575827ac126608b305b587fcc4f613183877082fda430708031c184fa0e135a0bf69741c2e4c1285368384098284c3ffa287105a14ca0e68820b669141c30041e120d4105a0820c418620a3107188352416920f49077b83e0442fa0e9d073683cb448060f250452832dc126e26031a1482c9c11b60dc7045182d324c072c0304518d00c1c8a2e4111f88281a58070dd51a01c228c629124038beb8abf414d20d09079d822ec197608db056d87f6c164e0e7b0703887f462fa0cb706ce8d72453fb0d2307918f76243fb3429049b8cc04164a0cb704518251255fb0a69068483cec11760cbb046d82b6c3fb60b2707038adf4685209370592832dc17ca3e5c95bec367462fa0cb705f283914188a0d1906ee8348c5d51317d87128d77242fb099d05b5833ac73220933065982cdc15d6085b058d82d0c1a86207d06fe82574150637bc903ec204c19260e831bdec3cdc140a33bd15dec2b842fad33bd879282294196e093705f283bf46a7939bd842d888b2537b0b090409833cc10d60e1b1418838241a8625010676834a415a634d11bec8dd72497b099d1016824cc1c360d9b05a18350c16c60d630fee83cf47ab9333d84098216c4562089506494d4f61b3a0d250792822941d6e0cb7049b83864188a0a0707038241c11b60adb04ed83dec164e096705bd8261c10ce0efb172085f6414b20c5906ee828e41e460eb904f1833444bb935dd991c83ada4bbb0bc5071a4e7761a9a0eb504bb4c7761b8e0bc7046d82b6c12ce08671d6ecb90455bb17e30ff182c8c56b93cdd874682ed416ea251904e64e376161208130be483bd446b93f5d84098284c5a59375d85848de4440a13b5d86758af4256bb0d9d118c8dfc246bb1f9306764f576133a081304ae8cad415d60ad319584c5761a9a092305f64f97611460e44972ec204c5d9a279d1366824cc7d3a0f5110f682d0c1a860bfd0ffe83bd4656a0ad3064e4fe7617fa1ffd17304de767b920b4293cec200416120e3305f98cd444d9a0f5105a88aaa41a222ca094cec312418a60f2904aa4fa761c360d1b0499822cc1c660b8b05ec8ab941bb13c9d86098259c13ce3f08924ecbbe44e39389d858482c6c76e20cb30695833ac543a0954938ec2c2412560a6b047582554193a1fc906764d476102620e1190e8a47610260c93108ec2c2410260ed30569825546ee22a1d8fe483272643b0a130fc98dab45df12c1d870d8346c126608b3071982e2c115624ac9ff6c2c24133a081305a18350c107a374d05ec82b4c1da60b8b064e822cc19da092b162c487b6133a098b070d8dbb61bb208bd06a14ebb6133a20e11f5882fcc117a3ccc9676c204c142609131a3682d0c1c36091b068d824cc166608b3071982fcc19160b4b0415836ac15d60e9b042d825cc1c160f0b05d582e2c11561fab05cd8838417b20dd9160287e545c29346d84ce8204c1bfa08530fc98257415d60eeb04f582fac12660b33045983acc1416098b0515830ac3fe60ab305ec8376441c22ead9cf2825526d5b3a2d064e49ab61026365914568280c51920c830ff589de4192524ad97c489cb41bb128ad84ce825744d0a0aeb05a1824cc5599272d84008267418320a3d1a30836027a5b17a518d44b4b6161208130fc98314c16860b1b1b38832cc1a560ceb149c82552745b266105844a8b611b60dc69916c2ccc18d5222d85848204c19262f5105698274c3f92314106a1480b610b60b09040983a74153a25cd06498ff441e521793177c8a28416c525cd840982b4c11a60d4315d08358a7d9b1fbd195a4bb3616d634cd1ec849b3610e63d811f884ab363fd60a029966c26342f2209d09e66c24cc13160dd89a66c24cc1c6633509c66c30043f820d089866c3dc41a1120cd84bd82fec1eb20bf89ba6c2674107a0dfd05ec8cbe41266098a9ea6c2004133a08130fc98d93412d217cf05ec8324c4ef2098a9b26c200416120f0904ce8204c79ea0dd904c58362c1716178b049982ccc11660cb3071982fcc3f1609cb060d8216c1c960acb05958206c11d609f3064983d0c11860cc305618275c15ee082f076f838fc157e179d042e8a7d45bea0a0114748317c14c60c7f0fff8e7d41d920d6d07b68372450620f3f055a82e1418120d1d064f82c84171a08a3075a82ed4177e087f04df836fc2ffe0a7f073f82ffc12fe0dff06bf827fc16fe0f7f047f833fc15fe0eff0bdf87efc143a3a411e804b7d610020d8110fa8e7d645ea370094fac323c5b9236f490fac3db441ea0be905014dbd6161222f5062483b2457b22d74917ac3c5413053cf584ce82a64117a097913ba82f644faa098a907ac2c241eda17c912dc8280a4eeb099d04f4820f4656a35751ebac2b84191d2d7587568b3926aeb080105848f2d47b6a0c4907b6837245f6a0a0305f48b1d41a422bc906048eac410552c758400836041c660d33049982ccc19e60f7319d24bed63fd6081b049982ccc16e6082b05798e2527b6b080105f985fcc3fe609330599822cc19e60f73061583ccc57920d8106e08ce92656b099d1a708204a796b0b090444834541e520929171a8e4d4145a33d51dbc83d0c13ae0af7041783b7c1c7e0abf0ff78317c1d4a31349c9ac38244f320a9c989ac7f34145a0a63121a4b8d610020859064582a2c12660b330679834cc18120dc106c0490d610020c2105008cf544a0208ef05028af545ba9))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2deb07af4fcee133a081307b6832744276093305758836465420a13058a8cf44538228850bcc825724277081305158255413a6390b0ffe8ee6a54770d9d047282b941c3e0a6f04518291417c60d191bf84c0ee11460a44901dc3c2418260f2d18cd8e66c5b3608a517b98decc41a2255b1f4d8399412ca08570bdb82d3c16be099f05318cb6c73313adb858d8e754428132db87ad8336c11b60adb0fd383c1c17c61fc50be18228c18e20e1f05988239418120cf30579824cc16660b4b05658f58a4ab70f0906ce8304c10da0c6d066b83ddc179e0c3f075f8217c14c6399907ad8336c2fb608db056d87f6c3f4e0c27055382f8c1d9a279b859189fc277370e1b05a18250c654232411d314b66e1dc209af07978fa6a7337094f04e78fa6a63370edf055f8fa6e1026382b06898284c455636ab164d822947e353c9b85d78dc6a5937309b05b5824cc1c6634091f8d4c26e5222331b1f8dc8d2c1dc2371b84c7832bc126e0b171bd14cc6e161237b3106888dac193a0e6d06e487f241eda31eb04998332c14560e1b044d8847412aa0d431950831f413d60deb0459832cc14b608cb1db188d2c7e263cf31c318c7746bd637a306ab8b7ae171a3b429af5c30041e12083107188e77263d70c8b05758ca8467a22aeb1375ce2741c2a38ea9575c204c1a8628eb074183b4c1906085914e04e3ae73aa389c9475c267410260d4305a183b4c4d5a271d041e822cc1716205891b5c20041612081304e982b4c7f560933067982c2c13160a2b070d825541a8609c9047282b9465420c7d060483bac69c60b33050083dcc1ae13fab840082c2416e60aeb19508350c1a360b1b0459832cc1de60b8b06958376412aa09c90604834841ae136ab87348385c186e0f4f1955c7f3c6f4522ab840082674125a0aa51595825a41ad23b2b053e83b644b9a0b8b105082a7276570ee107474acae16120813109582a741d3a24bd04e987f2455023ea104aa484ae10260b6b0475833ac126608b3065982bac17360b1b15408358c1ea60d429c15c398c469623cb04eb82bdc105e0e3f1bd149f2e114a0f2504974af2e15760b07172c48f2e18020d9d1565839a419d20ee9048b828dc149e0a631bb98213c1e4a0ee11f254ab2e1dc234cb14658385c71960b169a65c3d3c195e38cb84528f92a5197273113a58f92c114a0f25049b8f02a4e970c371ccc4ed2e52a63919057c8984a46970f0906ce8304c1d8609c305e18375c1dee2c93052f4f92e18020f09048e8cdcc79e61f8d1f898962c10620e31049b832dc1d6e31dd1bd98228c14c620d107a682d3417c6390b075a8219c1b260adb069382fb24b173c0b1bd9883447b22390b06c9823b4193a17ed139888c6470c6348b12458298c4e15348b84cb8de8a49170c13045182f8c3f4e08db04b38264c7616270b85cb8e662761709951ea98360c1b3a0ddd04da8d42e1b1a3cc29285c38141df1390b84098324c10b60a5b0499822cc1c3609eb1950887b41686374d195a4f02e1e12092f069782c5c11460a63110c82f8c73621fa706338236c13b60abb05838259c13ce0d8705648b904763236f30ff2838d41c0a0a1d1c8c4dbce1b3a0c1304c983874106609bd1e094f3ce18020d9d067483ba4122e0a3704278293c14c6377297b9cb02452213773910c8228c2f8a3c2905f14cdce18020d9d064282cc411ca2a73067483ba4122e0a3705278298c443238230be24e9ce1de20ac89539c7e3450e60d2f049b82c5c195e0a6311698e66250e73f9306c9823b46d6620d11bd9c38cc1a660f330559824cc166608b30759828ac16d60e1b04b587fcc14b60beb19508b58a6d670c0107848f644193a17ed185988ccc18620e31075b8298c56660dcc9859c30041b3a0b35045a82e7c14c60ecd1599c209c60460c269199c30041e1237a30ff08204417020b97118c8c77470c60a631a198236c10761fa70bf1830d4146a0d8d04e84d0ce1b3a0c13048e87fec160e096704f383c1413262e4104ca85f8c106623a90fe28219c137a0adb06ee824ec1a4e0b2304da821c41e9a08cd056682fb4171a0b749169c3c241eb60cdb076d8376c11b60adb04ed82f6c3f4e0f0704dd8301c2fc60ac90782833544d613d5385f187e9c11b6096717208f27252a70f0906ce8298c70323919046d87e9c17c617e305918b90473120ddd06b382b242f6a0adb07788309c2f993f9384098324c10b60a5b0499822cc13160ccb05158226c1e660f4b04aa88344160a2ea305c28206410453693859882394170a2a9386048231412a92293877e826ba7927361306a24b24e17c61fa7046d82aec160e0ac9074a89ac27e270c01078483674166a08b5072b829dc1a3e0b9f04518298c17c61fa7046d82aec104e0ac9077882f326c271fb104604984e1e120abb063d82aa4159122139c3188b0a78270f0906ce824dc135e0b170657824bc1a5e3aa913788298c11460ddd110c82f8c3f4e0867046d82b6c15760c7b05838e4641c0e0ac91c0c83bc476322df1057c87ec416320aa904ea8351269c7080106c0828641a420ad89871c2004140217c106b8833641d89276387ba837d276c7081306498208c162a3d63858282e125ac70b4306a18d47474c60f6d064e4c58e10260e9d054e823b460a136638fe4891447fa13a63840982b4c1039326385848204c578609089631c2f5c114a27c49231c2b846305386385c38311c11b60bdb04b38299c75b937a393988e6624f47080105848204c3f2a0c530649833b43fda292307148a28c181131a387018354a43470a8d05a84fa8e54863a429751c2b647ea209849351cce941b021fe9056c4ca8e1ce20d15060482554150a08b1101082b1251472f230742822c46bb20ad89791c200413620de5050083704180625890528839e412853523854282b124a470b09078e880c25247080104098255411520c530538839c419260d8104d189ca41ba60ad919708216248471f9317a84e08e160e0f071811c236c15b61fa706b38cd026f87089d04aa8314c19d92bc386e4827246b86) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbd906ec8370448b130ef8584833cc16d6269097b7caebc5cde370105f98e8bc12660cf304c582f2c14560e1b189c8242417b2095512808d1625cdf08011237822cc1e660ef305c5824241c120dd906988916248df0b090495823ac1a360e9d06a182d0c3f920955070a8f532575f0b09106883ccc11661ff31b174d6be10021fcd1bd1828945b920da5075285e94193e0c5f1397898bc6e020bf30bf987fcc12660b3304598262c1b960f3314748d6243fd20d809397c34541ce220e904e58372c12660b3306798262c14560d3304aa883446b120e8506044d8be1892262f87648d0da745f0bf304998262c17b23db506ec4b0be605e0dae9a17c8ca46b51242f858483ca4125239349817c2e941e5a232919614bf3e686e0bbd16e783d0c13ae0af70417838fc5d9d2dcf9b67839a41c2e0c3707a787f3c5d9d21cf845283b627d9f3a6306a14bb3e666e3d009b67c3cb41e120d9d10a782894114a0d2511498c53c529e0efd06be823f41a5e0f2f05d78263c195e0ddd059383c9c114e0ca7046d82b6c13b60bdb119b4a53e1dfa093698a7c3bf4162d214f86ce83bf41afa08fd162782ebc131e0caf049b82c5c566d2c4f97b98decc41a23d9119e88d8dc57ee278f06ab825dc5e6d278f87848367418260b8d15478ea3c3f5a0a6d05e7830fc1d7e0f6f06ee83ad42f220b271aa882032751f390f167b4aa3e18020f0906ce83504168208310618838c41dee0ddd075a82c9c1e4e08db056d8371c184e35eb07a6839b41ec60c9d0bf683732721f0c010784836741c8209410ff08204418220dd705c08225c1bba090505938236c10760a7b067d827447bc226770bea8340c193208a312144afde1e120d9d0609829941aca0b4f05af8277c14de0f5f06ee824142f220b27046d833ec1d7232f785dc827a413fa3a60967bcbcdc171a0c0107848367418c20b6106ba825d458ee39b7047482ba41b1e09050bc8899dc19f60afb046d82b6c15760c3b177082b241ca209d0933bc3ae475c20b6506aa827f475b60b42963bc30041b3a0f3504b785e444b6e08db06a382034181a0e6d04fe8327416860e1b17dd824cc46d620d892dbcef1c1e1139b7860083c241b3a0c1304608336c1db617db056d8276c3fb60c2704dd82a9c15923f3704e18370c1d9a0ca905e64fcde1bba0d9c979bc367417be08bf05678acde1bba33379dc08e662466f1fa70783826ec16ce0c0705648b9041d2a0ef11e9c4f8de57960f08971bc3ad4117d363787b68bf1c193a236b040e8ede4464e0e6a961bc3944159134379ed38289417aa17d505508398c174a0da5075283cb45dae356707978263c195e0937058b8b79a4baf0d9d0bda839d41bba0b23185083b8a5daf080104ce8204c6aae0e5d04618330c15860c9f062f82cc411ca0b85066582b2c12660b33071982dcc13960af306c5838ac51d226a304aa4d55e4ace3d9117b98decc18020c6105b08be5c5d2e08570bdb82d3c16be0e1f11d38230411ca0f5b1f9d8236c1ebe0bb506c68fa5a5f2f0c01066b83ddc179e0c3f042f8227c118208e507ad8fcec11b60bb506c682cfc7d2f0b8715a14ba5e176a0d8d1e4b82e7c1d6e0a4f05cb8b79a792f0c0107848e45c4a2e0c310718832dc11ca3f3b04bb83ad479ba0b750bf683e1c193a0adb073682f1c6bd52517960b8f05a722f0c01078487f841022099704e88239414763f3b04ed8355c108e2b429e0bcd79c5bcd2c178600836741a6a08b505ba82e1c1f0e08db056d834ec104e093b05e38a50c10e208e307a64b79e46ce39989af3c30041b3a0813047482ba4109e08e51f9d82b3c1d6a0b75153d82e1c126608db06798262c19960a2b070d8226c7a4e397b1b498220c18fa2e8304114ad9e2f220903060648d9e176a0d8d10934b59e174a0e8e9ab3c2e94135d256784008267412d20d6907b4831741b4a0ea50fc78313c11ca3399066582b2c12660b3304e583a6c1b160e2b07b582b6412aa0b151fe883a8c1d3a080906e248e9e1d4a099e9ed3c80ec168a0d25155383d0c13ae0af7041783b7c1c7e0abf05968de8a754f09b515ae4aa9e1e5a24a71e5348a9e1dc20cae9e53c3b84135e0f2f1e4d4929e6e4e0e69070b830dc129e0f4f04e78caaa6e4f2f731bd9883447b2231269993cbb84659923278499887b27a4f0f09055d82b1c15920a1d072882c32624f25bb16e34849e1e120f5b066d83b6c11b60adb04ed82e1c1d8e09bb072382dd415920eb5050e8394411ea090c9fe3c3a3456852fc787b68dc1c193927c79b038304a778f0abb056382b241ca20a1d04864b71e1e120d9d060983184468e1fad0436831b419ae0f7705e7830fc1d7e09491ccc83d6c19b617db046d82b6c3fb60dc7059d8309c154e0df104e685ed41cea370906ee48d1e18020b0906ce8204c7a0e0f6d064e85fb46e0e32a1063e82bac1dd60deb049982ccc196609b3067982c2c13160ccb0515884ec1ee60dcb046587e54179209c9047282b9413ca0c0906828e42c18e234e304698c38c196a2287164382cd4116a09cd06c68bc1c104d228786178bdec6a152c8786ce8304c7e0e0ec304e18375c1dee2cc29f83ce18c6a152f07959082dd26e0f081317dd82d0c1a861ffd05698e42a7a0f0c0106ce8304c700e0d35059a824fc17be0b8d05ba8d81e170e0c47046d82f6c12ce0a67172085f8c3fc617a314784e01e18020f0906ce8a7ec538636fb118c8350410620e3104bb8c77470c60b8d075a897ee16ea279b07a64a7ee18020e4106eb8355c70c62dea9b7dc30041b3a29c31bd1823a415d20acf05c683ad454f6093306798332c14563cc317bdc2e1c188e08db05ed8259c14ce2e411e2187f8c109e17c31b494e5ee133a081319e8887b46b120b43041e8a2b41426346c953dc2bac654233d106c785e445f760b4304fe8eb84176a0afb16a882dd25f770801068d822cc17160dd91ac485e6417322685060c836024b770f0906098299412ca08570bdb82d3c16be09df1ccc83d6c2fb608db0fed8281c170e1fa705538a8ec7e76) (ReplayFast.packedGroup 6 0x8ed07b69298472160d4307698320c12aa2f7907158c8b47fd9761185848267410260d1d26f08284c15a608d304e98350c1c36091b068d82c6c12660b330459832cc1c660dab05758b8441e160bab064d82e2c11561fab05cd834ac2f1a0bd906ec8255411ca09c921f0830b4a7c20a3d061e82132a7c328d906118213287c3099d20b09d984583a0d2ca6f0c267472162ced10f6824cc1c660bf30415839ac10b676e106a1822f41bb20b8b0459824ac8d4176e1848d8346c16360b330459832cc1c160b8b069582f64f9c20dd8a170c7e34d9c17ce184099958419256ce184099768411660f33047983bcc11160e8b05c583b2c1e5608ab0fd5827ac15360b9b05ec83764f8c20b43070d8246c163609330599832cc17e6082b042d8b8441c160d2b2530832748ac20a1332b0c27945d59456184ce8204c192608d304e98255411ca5e6120b0c258c187a0a22af30dd984583a2fcf06965d986133a095d146c82af42f320a7511b5834b294c30b09068e87f2411da0f6d13755f18610020b0904ce8204c107a095d065e887b4117a0d990fcc85e6412660d4306c082fcc3f160cab17088246c1d820bc106e082ccc1c160eab040d98e843f261fc91c1258e86105209e513b18280abb43092b06b58346c14b60d4305a193084d342093323505a686133a081304c5887b417b2083d2b508284c1da60ad3192289ab2ad4308131a368324a8d435aa11d3183272b5430b091b318204a954308010584826741cd2096906b483da41c2e0c3704a783d3c1d9e09cf0fe783c043f3a09d904c58362c171609330599822cc2f660bf304858216c15960c6b064d831cc11d60d1b06a182d0cb8426e2104fb82294145a55213a90c22245a3d552185848204c18924e212910910843fe20c9d0fc98324c1da60e830528822a2dc4317a51f945388610265221064e87e4c19da0c930411894041da60f8519ac5488616122f5107948bbe2f8430c75069657086125a0ae104fb530861026080305728914419254421858483d44434638dd126c520861002099d3be0825a41ad20e4f0767827649f8330df3c405df066cfe6bc1051285e9442fe73c133005af06d5020f2d2ee05cf061026091305898283c114a5700aee0d9504f3820dad06e78337c107e0cbf2a405e706c3821fa506a78257c11be0adf3780587061e120d9d060999804164a09253fa0821b418da0bcf061f83afc113e085f0531833c41b9a082706138389c11b60adb0fed83cec3f4e0f2704438f244146a08d506f18890c184a0f231c9c5fd0618024f4107a09d9029e830f0906099d504a5020e6504b28387c133e38df0531833c4160e08db079d87e9c79220a351ca45d5061b3a0edd3b205950642fe5e4120a094504a5020adf272082a3aa2830d4f2720837da82831fa527208383abc8308df044793906114a6600bb20c3c241826744106d6821b418da0cd705e78237ccc020925042f8298c19e20dcd3d408309ae8830d9d060999e0413ba0ec304e18370c17860e9306eb82b7c197e35df330082c94124a0a9f1bef8297acf030c0106ce9260419d20ee9048b8353c169e0dcf330082c94124a084f05278298c19e20825078382b6c1d7629a91cac526061e120c132a4087e941cca0965042b8337ccc02092504cf8e37c1e0e7a81856d8336c55216a8185db82ddc45066600a940d520412be083f330082294164a092519af8343aa9030ae13280592061bc60cd506125e2061026098b05c5824cc116608eb068d83a74153a242305a15bc063f2e31a8a780c5f6c54422a42ab80c267451920a2b0495834ac126608b3065982bac65f20b8b058d8dbb412b96d01859282494143e2d5f074f5940642fe7e0105078229451920a2b0495824cc11660e3319775f806cc0208a505928205c101e08a32d00598067b220e9d10ff82a72b40335ff0475833ac7b223fe10459832cc164a09250bfb82e2c1636080f060782f941a860a6304418dcfc5b7e1fa7043385ec411b60adb05938381c7a020d4504f48346413b20a9915a44d7fe1d3a0a9d073685fb44dfe21ff84098fd747216259f17a849bfe18020b2504928203c181e0a631b9f87e9c10ce08db056d83d6c104e0b2705e38ddfe7afe08cd0bd887ec466ff3e3711bfc328411813d7f860083674136a0db506ee8230410ea294890bfc3c3c790208a51ec84d9fe16120a89074483b24773e0a25045282c94124a228307968c37c567e0c0f0407837dc1c1e0a8f06878223c102e0a6304518b6fe18020f091b9f87e9c10ce08db056d83d6c1576082705938f8dc1c0e0ac91e8082a641d2a0ef104ec827a4143a17cd1da587ed413aa3c929b9fc378c17c60a331fcc4acfe1e120c131d1f87eb410da0c6d042f8227c14c60cf106e68228c17620827151682d32747f0d9d06098a77c1dba09dd07618270c1b860bc307498375c153e0a5f1aef8df7e19e20bb1068483cec664208db0fda8209c179935df851a8a6a443620de294efc3c241826295f12af829941cca096504cf8ab7e1c3e08a305d883914140e08db05838e37e14c60cf10fe24c37e13160b8b0499822cc10b608eb068d8c58c1a85335f872b82e7c1a3e2d5f86788d2e472b1255f97cf8817c6351295f860083c241b3a08e907748245c169e0a4f04278228c1762094505038381c48bf08db056d82aec11762e1e902fc2e7c4f3e0d1e97cfc2e5c132e279f85348e562773f08131ec883a74153a08ed1cde8e42c4b3f093305698ea02533f099d0409829741cba0f43066182b0c1e26089304eb823dc15ee082f076f838fc157e179d042e8384c1a262c2f17678d47a4e3f0eed04664ec7e1c2a1f951cea8350c7a9a0b42968fc3b245f9d351f9ad78a87c144a08a505928323c743e0c9e970fca6a415920b7106844e87e195a3ea2950fcb07c191e2dc906568cee2583f0b0905f88bdbc11120aa1040082c24485e30ef0499838cc183632ef045987f2c125608eb068d82554153a0d4306948260c1c1209f3065985e2c17b22dd906ec4cbbe10020ef305c5824241c12)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdc7049387e9c9b520d7507a6835341ca60beca6d4c2dd4754e17e2aad4c30044c020f08a2d4c30041e121fe104088304414220dd706c69da24152e6ca9046a827542faa0bb535548236c19f632f7133b5aaa61b3a0bfb0593837e47a020b831c318f02416e96ca984e8820ec187608db056d82b1c15f6267704f482f64171608b3068d82ed44c860d42af94c32543fda28853b94c2574648a3c61057551ca618020f092094820c41c620b49077b825dc171a6129075a9c4a4f2520da50752832dc85920eb6bc94c367470c6231918ee897eae25308fd06be8aa3ac2530a2d15de504a61b3a0c133a1483b0c1b860e9306eb8357411ba08bf075a8a70c18c20b6104ba8e664736e0f5b07768236c1b8e094cba14c30041e1279c90ff082044142208c906ab82e341d6a73c935e48274418760a3b056d8276c168e084715b382dd42f6a390eb5e4c28d42faa63c8b9e4c23f41afa390eb1e4c36744632386305ba85ed41bba0b2315b387f8c64620b46bce4c3c24182652c90532835941ebe179105c683ad4d592399907ad8236c19f60b8705dc82dd4120672c8b564c23f41afa2bf6b964c5ed457ed52c9857087e34a99142c9868a95224b9930bd93664c376410321fe91010553261e120c6105b08e6641eb60cdb076d85f6c11b60adb04ed87f6c170e0da70fd38239c16760c2704dd82d9c154e0ac91e38820545c823d011d54836941d4a0df127248364c92915549875a82e341dda080d04e88383416e9494986ce8310c53320b2306ee8c81449120b8d0581539261826390b05a987fb413263b710491827b4fe120b42b924c2b84b091524984099d8c45c220bd9049985fa41c3621ed06a182d0c4a0208033044561261b3a096f0677961c4440217f7044b829bc166e0a2906c68318473320f5b066d83b6c2fb608db056d8276c3fb60b8706e387e9c16760c2705b382a9c5c823d01139883a9410de0df1068a839c4491247f1060483774126209b512eb82dd2ed130f1531448e42c510a0e8306a18386c4d0a093306cc8ccf2c513081305098bbe476f208b306cc82e2c1bb1548984c582e2c126608b3291089272d1132ee104dd9c22613b60edb1ccc58226656a0ed317bc5fc2613fa0d52af84c262c1266333ca784c307c2fd20be9101059c2618020d9d07a0823a419d20ae907748245c146e0b4f0617831041eba0add38f88289417aa17d5056a8f644fc120d8f19e897bc41bee09a504275f82616120f09071c961c418920a290570837dc1d4a0a4f0738834548fe20c0904989602415920abb046d833ec137209fd05a1910261c3634d917dd5602685620d913158833ec13f60adb046d82f6c16760c2704b3821ec1be266b1061451fc619e60af30779827cc12660b330459832cc1c660aeb078585f2c12560d1b177c85e2c12aa0d4305ec89ca467123880b8f8de2c4109e0b251ec882b849de15ef186f49d8c417b14ef185848304c18860df719e88363c120a58710624828a48ee208d504ea8bb8415760ebb06dd8236c15b60bdb067d8369c2ff60ec70bd38251c4cee09b90bc883b4411a20b03047a83be4152608431f7051dc61e120c132fd882b2415760ebb05dd8236c15b61fdb067d83a1c1b4e1fa7059d83c1c184e0f67133b8b9042f220acf05da999c41aaa0c1504c985e8c183a17c52b38c37c42f9966718621826e41c6a09fd05818385416860d9304918a2141c36390b06f189a1412661fed06518320c1ab60dd2ac38c2fcc1816093307598386c1cb60d4334d082d0abf630f09060982924102a0d9121588910419f60afb04fd8236c15b60bdb069d82c1c150e082704b38261c10f62e413e58838d41be266b1061497ac412460e4d04c985e8c3fa60dccaf58dbc442f46179506c695ac612a209d0b358c304c1cda09ed064e8264c2fda17a305da85f32c5630afb2158c2414aa617cb186098298c2f8a0f5504ca8264c12466f112a985e2c618260ae106fb8cf441b1e08a305f282914140e0e0704838236c15b609db05238259c10ce0efb05738b9041bc617a304c997b4411ea0bb506c6824144b6e553186c883ae2ca630b09044483b24fa220a25065282294164a09250fc6928c4f84217ab331887eaaec63098b05c5998c6126608b305758216c1a362560a518d7944a8624b913be88303c133e0a5f05cb8307c11466190aa18c30041e1208310618828c4196e17d7059b82f9411460e45070382b6c11760a6906845df461e120c1325c89cf4414ca0e6504b28ab7c1c1d73d1860083c241b3a59d1069a8395c1a3e0d0f045182ec4c9220dc7122f82f1ab3a34cd105478205c2fee080f045182f9414c66ed0af68c340c91216ed1b368828d41bc625510fd359b461e1260910fd38319c11b609db055d8259c1b0e0ac9172083a54120a0e34a668c36741826575107618270c17860dd7054f833bc6bbe0be505d883914c6a20e07046d82b6c11764550aba8dcd4496a23d2ca3a8c3c2418260e9504ca8d66296a308a304cb5cd46a6220a6321a858d461e764790a1a8cd77c68924551046d87e9c1bc60dd506789ce428aa30c01078483d6c15760b07056483a5416e20c251c6688dfabca30c0107848367418261fad06368335c1eee0bcf061f83afc111e089f042f83dbc11460be505d882d341b8e0bc70fe38236c15b61fdb07ad82c1c164e08670683835141a32091906ee8230418c608f106ac992028f230f09068482dc474022a90a5c8ca57c1bed739186008d1246bbe38cd38c88236c3f4e0de3066a830d45c82397105b38309413b60ca11c6c5c64618020f5b19bf586461e12086f060f82f9417626291046d83cec140e0e4504428201c13b609bb05648a6a461996291878482aec3ff60ac914d4822141ee2285907225924618020d9d045a8347c17620f4ca448c304c5c822f7104c9582461bc60be317208ca0c7a016f11867d82bec11b60adb1dd259c4619f60afb046d82b6c15760c3b19935cc4615220828a988c3c2411920dd717cf5f446161208131ec890b8417e27611064e835b43f92) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4820ad22c200414420a50a522c386c1636093306598ed72848b0aa1201c8c60ab88b099d1fce8204a988b099d040982dac19d60933065982bac10b60b1b05a18fe741a856045995082d0c1542099d05ec8ebb47221778584098324cd20a271d1bb8832544c5d6b858752836942f3e0b1f2942824cc14566185045987fcc14b6523932c2c2c2410260c49068a8255419ca0c9334828ddc2c30b0f3304f590a12fd0b0b0904ce837a41eca0955068a82c54122a0c4919d08dd84100617dd1f6654a161c660aeb2142cca84f2097c858452906e47eba20d115e08ca82a90b0d8d16f39121614927618bc42c2c24114a32a1063e87ef415d60eeb04f582fac12660b33045983acc1ce60cf304c58292c17960a2b04358386c3f660d0b05458266c16b61ff3052d82acc12aa0c49106889e8af20b20d13fec5641614420c50b482c2c243fda362eb882c2c24102608ed14ce50416100a2182bf02cfd7473795e05a37c8289418aa08a5079283494b3f20e9d054e839b42fda7005114983cb41dfa0f2f04c782ebc195e092f06978f40411460a6305938a8c46e7d480585b6896c2e00b0ee107978263c175e0caf049b82c5c135e092f06978300414c608ad11848fd04114631dd05f187e9c11b608271bbf577e619b60edb056d8276c2ff608fb281c517e6161208891317567e619d60cb3058d8350c177a5b39239c951e41dc20f2f05d7832bc135e66f984568de8a8df369393d3c9cbe41cd208cf213c5cbe6e1f20bbd06a183014c9f20e17061b83d3c3f9e7839373c593e684f20935052b831dc147e783904575c3e681f2094f06af909e281f30ee137bc5fde61ce209712adc5bde6dcf257790457909e2aef341b9049a8295c18ee1fdf051f92de61b1a0c611ccc83d6c19b60edb0bed8236c15b609db0fed82e1c3f4e0b3b061382d9c154e2e4105da822b44e620b75075298ee2dcf3080104ce825a41ad20e8f060282b62f4f3098b05c585e2c126608b3065982fcc96714279a0dc96ce4f67222a7339c991e4a8f30ee1049b591e61dc20baf058b83634176a08ad17678318473323c9b07ad8336c2fb61fd507528236c15b61fdb05c387e9c16760c27055394ee616ea63b98784836745bce09b50524837741be22488aadcc200416120b6b0475824cc11660e3305f983bcc53c20d80a0dcd2ae47b060c05255c8f64415d609eb0499822cc19e61ff3301c5aae655020d62a55cc2364180a32a13fec58ae61b3a0c1314e18e6641eb60edb0bed8eaa411b609db0fed87f5415aa0dc70fd38239c16ce0aa704c98248c1aa608cd0771824f46fe167398770826ba8e730ee1058b5ece61dc20f2ead9cc3b84131d6b3985da95c62967308eb04f9938e2a6730933187758ce6155a3aa8a19cccb342f2230c30728828e4ab523721040a90ac412060c98ac9cc3814ad616939870d8346c163609330459832cc17e60ef30675938e6c0720a9cbb1cc33b41139563985f987fcc126608b3067983ccc41a20908b91cc83446eb95239ba9082c22c4730ee106d7508e616120b6d07b68cad43fda0c48ba1cc24cc11660e33221cc834465dd783997408ee046b516839851c83b6c13b608faa81cc30e41df1603997a182c22807308d93fecc2c24102648210fe69b76410921fa50fcb82edc1c9e0d4f046f82b7c12260b1339e095c04144a6d00b6ecd2a84ddb20dad046b82ddc1b9e0cdf065f8f20442fe3d910bd282c94124a0f1f16af87e7addb36531296c99b6415c2088eb36cc2c24114a33d11ec8961c418925d59252c54b66ce126b59051282294164a5f58b66cc3c243f4e0867046d82b6c157617bb056482e44deb148d9841d828ec11b609db04b38319c7f115f59857093d62deb317b11c5053d662fae0a8f06878383c102e080f27808e662d6b30b091ec894924b0e20c49051495964e4915d5984ce8204ccab23b79050997ca2cab3080104ce82e7443da09330719832ac1eea4b99068e9dc6472160c953f4c8320c1a855659a58c969645cba6599352c5696694b26a5985708343a94b30801058482674145a7f99064e87fb41a520f291c85952248fe22ef905ec83764181208b306e083ccc1ae609eb188a5fe66133a0d1d3b8c8e42c76e20c9506a182d0ca91226ad041e82f6297330c9d17a8948843ffa08b31bce82e2c17b20dd9076087e641b01659984ce92a641a3a77191c8583254510a7e9906a18320cee517e9984ce8386c1a3626850499822cc19060d5b05c58374c197a0dd8a54cc200416120c9d0ff6834a41e52390b1dbc91fc43ffa2ef910f683024168608b304998246c17160cab059982f641eea0bb306e0822446f397719b38c8204aae3327c71fe359c6614261f9306298ec7c62820b42a58cc3c24182609052394833d4dc320e6506b28215c2f6e768904f782544e23217fb056d8336c7331711986fc8942c11060a9906a18c9841bb16e19a2d4836348fd1761986ce82b8418c20b611ccc956a41eb60cdb076d85f6c1b220815046d82b6c13b61fdb05c38369c3f4e08e7059d8309c16ce0aa717208f4046f460da50752837c4929224890491827b463460ddca3f4dda24f8d20bb52674997a4103e0951063082d84733255a907ad8364411b6083b04e8597a618c20b611ccc956a41eb60edb0bed8364411b609db0fed820ec14f60cfb05c387e9c11f60b670553827445c823d0104a8936a416ea0a3906d2826d419322676a674c30041e12091d0418830c41c620ef7072483cdc12a20ae10beb999a411b60b8706e38249c3f4e7b6906ba8c5741e997b6985ba826d4fad2446915ae8b904179a373106b35f5a61b3a1fd524b4837741e4e0adb061382734179a17ed0471991a292d30c13069e8922410c63b79061383b8c16a60adb04918359c13256669852382b1c104e08f5068682f3411060a6306a1910241d6d7c69851a85f5418d20bb522345d1a61d8609c306f1591a661c20b4ca234c30041e120c6105b0956a410620c31071883bdcf75208db041382c9c179a3d011c318ea9c16e97ba9860982474170e) (ReplayFast.packedGroup 6 0xf5b06248e66412de0d1f05cf83454565160f5858483644a6ea0aa105ec8262c2f166cb50499832cc17e609f30624838241a527264a9bac2c7418020b0905508208417b2098b049982fcc12160c493f3a827443f22617505cf8297cec316175868a839c411517e7586ce820ec187608db056d83d6c1cf6399905ae83262b4eb0dd905ec837a49e117275874c83762a4eb0c0106ce823a419d20ae90774820dc1a9e08cf06e7820bc185e0c4107ae82b74115a70b52bda83aa42faa0a6906fb90e94111a5bb4abdad1ed4114a4b34a3dadced496697bb5aada900d2b76b6b3905675aed612aa0ee52c5a5ced6175243a5078682234159e4db505ea9ace29b6b69b5359c5d6d6170e22c2aadac3c2419f667113cdac236c1ca238e8b4dac3c2416aa0ad506d283a94109e0a4f3db28363c2f220eb9067d82bec1bf66711046d82b6c3fb60e51055d830ec1f0e0cc72aa482b22d96b098b0bc5824cc19660e3305f9827cce47158b58bf4834e465c20e42b85adacd4a16b0ba9259a582d610020de9076c8816417b20d81056083304af4a0b39058283a6410716b35ab1a92cd615c20df6b99ac200410260de907b28255414560e2b0495824cc166608b307198392c15960c9b05c582f6440b20d81056083304108a0ab905c985ff41045563585f890e94114a0f0d044682b3c1d6a52e52bea828d411aa09d5041a8bb8415760ebb046d82b6c19f60a070bfd83c1c9d2a178f3fea8363c806b1791075c5ff56ca2a5a65052799b541ec617c4abeac304c18864f55061a83d541daa0e05048285e3c1b1e5ad5052799b5412460f630be282c1c1e0e0887046d82b6c3fb60d4706d38359c1c4e0f0304c982ed4183a0ecd056883134141966d5853185f1478520de2ad6ac304c18865a6507b299454109e0a0707038241c114608db056d8276c176a0ba704b38219c3f760de3056885e8c1326084305768f49c2f620c28a7aadb0541b1e7695046d82aec17f60b07054382e9c12ce2e4128ca9ee54149e5955071a9ed94130e084f056d8228c1c0e0a44acaac304c1c2a7655202a8228c1246084f04c983d94172a5a650bc75d95618260bd304c982bb4176a685504a88960413f20b910441964e418760adb070382d1cca2a0a0d04aa827f41a5620c107215a1561e120c430bca8210c14923d26a02ad23641bc60867063382b6c13b60e0706c399454ae297b9587848304cc42a0e9504ca82b2413260eed04918298c91b20de304338319cd9b20adb04ed8213c1c0e0d8707b295c52a32b0b6506aa93a542f1e5a6525328293a9d2b095112855da561826083b05038321c1d0e0d4706d387e9cca2a571506ea83554c12a0a4f2d329ed942f1e084f04a88942c11461fe50bfd8378c15b60d67198458256be2a09d1072896452be2b0b911de48228c12460a14ab8acc0ec109e0de93a8a96994149e4215070a825541456092b0499822cc1c660b8b1ac45d4562f1e5515b6b2964e2ca2b0b6507b28c0ec109d591587848310c14c646152532988541e0e0dd5056d8378c1d760923056483c0ca42946158621833541bc60923078191d44a42b0eed05065885672e24a64a10ac38d472e20ce30be25b0561e120c130bc89cf9411b6083b067d82744b2720eb9072885e3c16ca0d55060a82054b4ca0ac9052783aec17760adb0fed83c1c1ece30210be25cf961a760abb05838209c12ce2e41078482ed4c3ca0a4907288ec644b026711052785e3c1d720b652d32587961e120ac9040a83ae415f609fb056d82f6c130e0ee7071a96a94183a17a304ca959c2a5cb0bd50bea82d5415aa0da5075282b8c109e0a4f05da9ed941b1e1791075c833ec13f66711046d82f6c1ca20d3b04138259c1dce0df12d52830742f997b6587b2969942f1e0951128590d9417f5636587768253286cb08db041d82744dacb0aa107089d5961bd20f6505ec8262c5d420d8aacb2c3c242f2230c3041d8910411b60a4912c05f9961ca232ccaf32c24541d322460a732cca84114a41b905f58cf0441a17a659f6782a72b4cb0e99048a8a70294cb0a630be25c996161254650494831243fe65639045985fc41e6632eeaa32d0194e87268650535823acec7168658409824ac11d6095506298227280cb08130515821ac16d637c2a7d2cc0bc115d77a5858a8324aaf4b0de904c259e9610060ee5065c5ee9616120813079483254193a0b6d064958e96b20a0800a1d2c2fc4bc4a1fcd051683b84cb4975a585da91692ab4b0ce5064959696e94a4ca4a2d2d5c647f8e1fd505aa82b54170e0f8706238236c15b60bdb05938259c13ce0ce7053396a94183a72a4ad52c304c132609232f685ca961b3a17a3041983b8c1b0620f0ae52c2d0cb88a0d42a652df314ce4974a5a94282294c30a79050499822cc15660a2b05b58386c3fe60d6b052d83acc16860d4305f5971146a396725858483cbc175e09af058b832bc126e098f28928dd8418922ecf1b8d828941b4a0ea50497834bc1eca0d1504aa828ac63220d2aa892c28bc120a2ecf3f12d52141e115e25840993f04ef8a4c451b4183a74153a0f6d252282d0c1a86250105fe82b4c1e5a32e10649888c414b60a29045983ccc1dc2790520a282c5c195e093704c7838bc145e673905d783634140a7618bbe2d471473220e9d054e83b848d8a56c5079782ebc135e0b17049b8263c15423999079685f6c3fb60aa71e8089cc4144a3f5d3f02824cc537951c5bb6283b848d8a0b170517824dc131e66c4bb62c3b84ad8b46c5065759b16120a5ac4a362de41469a274c4ad62c2b84dc8a69450fc69fd141dc274c507975f3161612088907648b73c8bf174c5a94282294c30a09330459828ac16d60e1b052d83a741a867c85148e5fd1615424039079683b84175e0aaf04d78e66418c20b6107ad83b6c2fb608db04ed87f6c10760a7b067d826ec11f60aa7177090ce47a020da515215a5161c1e088f30a283cb4bc896145bd2282fda828b0e0f3c8283cbabc8b0a8f1ee15b9161002099d04b4835a413ee21cf1d955e9161542))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6edd074782a84ffb20bbd3710827dc114a45f9373c8262c1266441d062783a946f456edd846c8b59c685d76ddb36e8c0bc1d1d66dd858482364180a7d5d078682234199e0aa1057083184733209f707ad83b6c114a08db04ed9b9e4107609bb04c582e2c2f162ee10499822cc19660bf304a5839ac125608eb04f9838249c3a0c490514824a41c52222106bc964e4171d7d5da6ae827dcdabb09ad371053576114a0aa13d3c9b9e2cabb0f6506f49b9741671595d8575827ac126608b30525828ac10960a5b2db6579769cca43a4b72ec292c1c960933059982bac10b6091b11f0569761026745d057583bac13d609330599822cc14960d4b052d91272e8bb081319509be743f2a08953fce8200c2ffa0c93195a8316c71824b1cbfcec32e45b027c9cb7cec2674a43a095d298e8292c1c96093305998216c1c56091b254e54e7610260c93042d8296c126608b304c58292c1c3609eb36769f27410260855078a82254192632b5042d8316c1b32093305998262c3f660d4b076c83764127263a5258e52a76133a081304aa948741dca40ecbe4ed13b41c855c9d868a964b2d93b2261049553276b13a089d12508ca82c93b0f65305a5127664e267a50649562761752721d105082272e13b0aeb04f5837ac17d609330459832cc1d66098b05258332c109608cb0559982d2d63b0eed161b52c7615060d9907bc54c762fd217fd045c50c76133a0d1b045982e2c17360bd906ec82d8c1ac60c3d065e89a12d23b0cf30779837cc126608b3075982bac10b60d1b250e53876161208891931558761c660ab3049983acc1b360beb240e528763f36481cb90ec3ccc8871521d86cc82a0c4e424f6cbe0ec2544f4995c1d84c585e2c12660cb305758216cb039441d85f98272c4531581d8bcd92072d03b5eed060952076133a0813355c8aa0416c667ed064982a8c1ea6095d0fee8390acfdb099d040987f0c1726095d079e8390ae7db0b6d0ffe83dd46e9143ed87ad8236ceb695ded85848315c10ee0c48baf6c375c538555edbf768343acbdb0c0106ce823a419d20ae905e78363c159e178f04a896592fddb0ce1065757bb613260c152d5253bb610020b0905e885f4414120bd6bd76c264cb5db0c1d0bd183b3295db0aa107708b18c1c6d62ed874e908e415397ced840283014145d6ced8bf485ff41db20e43063c83ce289db099d0541825e414f2095d0bf483ce46b820ed8a076c324c12ba0e830bfe8390a9edb098b05158386cd76a0ed8a3b6ce6641e5a21a8adb6c204c1bd25e651594820e4162a410506495f5b617aa0b55056a836941d4a17a525368203c181e0d0f28b682c3ca55a616ca8b6c22348489616d85c6969b42fee0c6105b08e6641eb608db2c36919b614f60cfb219c569b6bcca55150ffb529b6874a0f0d044699334d8da0b9f2a3685e7ad8db686d068f82c7ca8db586d051c830e4a55a30c2ac36dc22411f5686db1a69beb4187208fb04ed83b6c733244cd04b75beb618020b0906ce838e4b25a0a290444834541ce26aad069a83cd4127e0a41066e82f7c2f2259ad04e8964e43f220aa13fe682fbab35b0f090609820ec187608db056d82aec1ef6096705a382b241472080d04a8837b4419a0f8304c95aab6c95a62ad2e5694ab64986083ab156c36441d220c612ad4572b613a259390fc882a84ff9a17eeb256c5e44d15a30c3341c8e662d15b0f09041d830ec11b60adb055d83dec178e0ac9051c821e4da5a20d10719834cc1e6609330599822cc14561fb306858296cb48a482cb696c367418265fcd07618370c8a5b2e37055698d92b25b0b09062482cc411ca722d256687fa41032202106ec8a70413160d8b058a824cc16663fd105d98382ce621722d84098834417420e330799824cc11660db30505828ac14b60a9104148255411da77a4a416c204c1a2a617504aa87fb4ab497fcdabfa9c9d2bf9b083b061d8236c15b60f7b05938259c15f60a39043c9c73417b2098b05c585e2cafea09330459832cc2f6609cb0495827cc14a20955060482e646a4571cd86ce8304c13d21fe9040c87ee44042090306818a7041bba09930672834f416a632b4a566c2f641b160b8b0bc582ccc11660cb30565824ac13e62a9304c259336c91a5f4ca266c37a4bcca708d059882a8410020bd93ab28262cbf1a178aafa6db1341c72474d32a68347cb69a0b1ea3a6c2e7c2f3e5b4dbdda8318416c27e753f32956a2c69b0bf30ff9824cc1166098b07998d62441a26cc8b2a6c300415420c6105b096934ab5208c1072883d6c19b608db056d820ec1af617fb19669e934851a17eebd26dd2344a155a4d87848367416ba0bdf3dda83264fcea0a7b3cda8cb32d89b080105508318416c27b8d04b78347c173e5a752f329c2341316178b3ab282cc4bf1b0933065982c441c6609f306c0825c418117b8d860082c24ab5208c1051483d6c19b608db056d820ec1af617fb3546969d413160d8b0bc5824cc16660cb305f98382c13e60c49129182b941ca24c8d04e88384410520b31060f9699415dd6a8d843787ebc1ca24c8d0bd790a361d325a6506ec83394be114c8daefc9d2361bf20b8307ac592361e120a49076483cb48dea75f52a865c23610020f6506f497994961a5a753ab28262c1b1657f5049982ccc2f660bb319c082942961b20d105d0838cc1e6609330459836cc1496084b06488aa82aa1b0aa10630984341c220b9106b785e7c163e5e653ab25843616124c0d05cf8307c10de399907b2969d41eb6098b05c58236c126608b3041d82fcc125659390624825541e2a0eeea606c3674c01a083b046d83d6c12f60bfb1ccc83374bbea0f59274a5803613a259390fc895fd4b4ea0dd9074c85ebaafeb0b0904c585e2c12660cb305f98242c13e60c4930ba839c4163a0e08aefac25bc1a3e5e6505f75d7d618020d9d2158833ec15f60c61046d82b6c1eb60d3b041383e1c73320df1069a82cd4116a0b75057182f328deb09e9307a8300416120aa1041082f641e32098b05c5829ec126608b3046d82fcc1256) (ReplayFast.packedGroup 6 0x8db04138259c4b6e5aed07769a074101a0ee705ed8231a89270f09041d8351c659a6b1d04065c24e15760ebb05dd8236c15b61fdb04738309c1ece5aed05509a074f226096ead89c304c11464a13055d83aec177608db056d87f6c1b8e0c2707b382534b5da451385768264af2270de935d19d594ddc60bd905f783844173e098b06c5964e414c6093305999236416960acb0be182c1479714a1384519304c1dda0b912cfe820342f8e09db07a35304e1e120c1312db82b2411b60a1d07288371c121a094d07638271c15da0adb04ed8359c144e7aecbbf1ce6641eb617db046d87f6c170e0aa71e8088b0ae7c70f0906ce8304c1d8609c306e1822fc176a399907ad8336c1db608db056d8276c1b8e0b3b0613826ec8a5a0bcd1d398a50addc7080131a69732413160d8b05c585e2c12660b330459832cc1c661f8b04e58216c1c96092b04f996db4b25a5c9d073882554181208b105428360417320ac4b071c2004125a721d348e90c74b83a08b30484838241bb20bd9052d837041a42561d06c054d8e18020d9d0734823a415d20a17048b820dc146e0d4f046782f3c185e0ee104c79598c1cc6527505de9d98c111a0acf05569ace2ecc751a3259a5598e144a0bd50bea82b54c4c6467d0bd2837dc125a5722b131c2234159e7fa306c7997b4f76a42b1338887e44a4ea0ea519508290c149e0eeb074c82ccc1a962f08bfd1d49d41b4a0ea519508213cb2ba0a4eb3d1c5fe43ff2080506029680ad7470f65399a9c274112a539d04019f2741c36091b068d824cc166608b3071987e2c16960e4b056582e2cc93951a3858482fc4a68608d9060282294ae4608570bdb82d3c1abe0b5f273e98614a50a43a5195087f34145a08b3049982ef417d61ff3049582aac135608eb052d839cc19e645f9075983124156620d106a899b0c1ebe7723a1f68e662ae470b092e6197974c30a528521d28ca843f9a0a2d0459824cc177a0beb0ff9824ac155609ab04758296c1ce60cf322fc83acc18920ab30514883441aa266c33bc28364ca4460bcf061782b3cd6720da507528213ccb0a0a4ea911dabf4ebda0c0107849408c10620e3107a4825dc171a0eb53c94836941d4a0cb732c283adaa0470f0906098310c18c20b613ae187eb418da0a6d066b82cfc73320eb505c683d6c11b60d4706e38369c101a1ff51b8485e441e0575c3b0e18355c176a57193ad2836941d4a089704cb9fa14172d61c39bd18e664ab520bd50bea9ae141eb622212afe59b0e16127ba504aa9e214193a1fed06948e42c18120ce539f6826c2b9870935052b831dc119e1fdf051f9f40cf1871fcd1ccc831841eb60cdb076d85f6c11b60adb04ed87f6c170e1fa7059d8309c16ce0aa717208f40455ba0ea53a2154d0e18ea4543049a8295c18ee08cf06af87f7c147e784304575150ef67258430fe683b84131e0baf058b824dc135e0caf322187f541d4a484321d282ef473320c6107ad8336c2fb608db056d87f6c170e1fa7059d8309c154e744385da83634a771644385509210cc7f97843b4fe9f40ab0876043353e919f2908717f90ffc82014b4056043840082c24c9060e8104f0837842fc20be7062b83d5c1dae1fe739c183014a7057383b1c194e0e1dc20d16b1c1c2364114a0aa11ec883a741cda0f09063082d8473320f5b076d85f6c11b609db0fed820ec1c760a7b067d826ec11f60aa717708f404fbba0bd506d283a5ccaba0f17055690ce412ae0b6d1c8582d4cc572087106c691212c9070b092a8182364180a6afd3e819ac0c13120bd7045293bb419e60ef30499822cc1cd60aeb04758346c65427a64b581d79741cc60817054785f5c111e6f3cbe81c295c3f6e0c770fef828fc98f95503a481824d414ae0c770fef828fc9f494903b0819a9f41dc20e36b081dabf48e720ee1071b9f1f2dc070ba9072a87f9c13ee0a0f07879c7f2f40709cf25fe5680ec4720ee10657822bc1d1e098f05d783cbc1c6e0d170757838bc145e0b17049b826bc165e399907ad83b6c2fb608db04ed87f6c107609bb05538bb84b7fa427d04468c30c155d5bfd8fe68f404fc494bfd8fe797772e7fb08b330c254ff611460870b1fedf7f4ebfa4038befec3b847a5a0bf721d29d7f6177a37a2aafec236c10760b8706a395522b3fb17b1138f5a7f63f9a0ba51a175c7f617520a551ce18918cb5fa20e105f987fcc126608b304c58386c13d66044ad7ec2b8417ad6afd860083674126a0d35059a821dc16be0c3f049f903f417520a55107082fcc3fe6093304598262c1c3609eb3022957b281fb5e7d0fe688a9c11b20d8d352c82fc4874a6185045294a14177a32a1063e917e41166093305ba83bac17d627c70ff9824ac19e60b330759836941d4a5ded06e582acc1a3e0b9f10688ca8abcfb22a72f2e9a9629cfb0ee1079797974ccfb0ae10707519f61dc2098f2f2e92cd2d4fb0c052d9c9ece4454e4739213ec3b84f8fb0baf049b826bc89794c7d84008c0bc897a09010440822bc180a081305509b574121e5e0504529a6f4a77a0a9d074e82b4c7eba7e050649824cc1cb60cf307598302cc07153bd85b5823ac126608b307798382412127abd2adece6642fb61fdb05538f404c67169bd85de8e6641eb608db05c398af416d608eb0499822cc1de60e09048499be4f57b0da507528247c1b3e0b3107388d002c57b0813054e83a7415a60aad11618377c900a53391118512f618ea5f3d0bfc9f3b4733217db0fed82a9c7a020aad3f1257cf61cc66f3d85509b0f4f67a43a507969b88417ed7b3d84ce8367418260bbd3e1e82fc4bc0a0883059e8ca2417ba399907ad8336c1db617db046d82b6c13b61fdb0fd38379c16ce0aa7172083774c6720a2505aa83a941a5e0b2d043183b8c12460993041985fb4153a7f791c9a5f0f617ee3e831e965b0f6ffb232a12f2e87ef418fa0bbd0575827ac7b06093304598292c14560b6b0ff98212c14b60e9d045698bb46f460a2506d285e941d4a710504078303c7aba5b6d1c045f776115a2730aeeeddb743f9a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x744307528eaa2f7e70f09060987eb418da0a6d059f822b41d6a6392bef9d69cc161d5df386d682ddcb4e60d3ebaf9db80c18ea75733f7982d5c1aee17df1e4083c3c1dc208eb39fe83abafde70b09237982e2417ce0f57076b9e30cc08546f38731905cce5e61fb7072f985cae5e754f304db8283c1dc20b2f29428229412660a2b1464553cec0861fcd36b982a8486e64aed07708e66419e60ef3071b83d6c2fb6093304598236c3fb60aeb042d8346c170e0aa71950972947a0222c3073b50dcea34631831f6492ae2dae70cf728d182a3aeae7080104ce826041ad20b69060b87f5c186e0e4f07679e80ac2e751a30487505ce1ba20be705db82ddca34617d6bb39c2234151a7a730667519ce1caa67a2bd39c2634b4e70cf52c3982894d8e608a5146183b847332787313e55b1ce48c60b25057082a3c101e39993c39c22b49e015873aea982b84f5a6688904ce8204c83660f43046182b0c1dc20daf2ade82f5416aa0da50752961b4a2660c9f062f82a8473320c61061c823bc1bd23cb9066d82b2c15b60b3306bd85fec1b167c1d056c83a643fdd41b3b399828fc1dc208af05508e66418c20f5b066d83b6c2fb608db056d8276c3fb61fa706bd85fec11f60aa71e80992cc115a30b0b259c2f5416aa0da50752944cc123e0d9f061c839bc1bd27c1d06f7824541d322b29364e82b62ce67080104ce9b4cc1ad20b690feb8393c1d9e1fcf077083a3cb06666dcb699d38cc518675339ccc83d6c2fb608db0fed82e1c154e3d013899c2ab44585513385b08e66418c20f5b046d820ec8cd94e33846c908cc186a0bd504568e6641eb608db0fd391db41b3a74690609508ce161208132c369a0cc175a17ad06bb832fc1e1e4c9d2c19c7f34efc56833b019956f4115a73e2a819d65746541603386d283a94a7a609b7146483a7c143e0a2b0495824cc11660aeb05c582a8465425cc8a9e9d774cfada0bbd05569dc8abba70ab7045b82d8473320c61257683d6c19e60af307798236c12660b330459820ec14f60cfb0fc58216c1c96092b219c96db41a6d7ad3840082c2415020e8106f082f842fc20b8907c482b5c1dae0ee1068b9a224a6a6586d2ade82d541b4a0ea505b08e66418c20f5b066d8236c15b6083b053d833ec1af617fb219c830e41e2e5a5d3e0e8325aa6a70905070283c5cb4ba0c96aea9c2ea4155a0eb505da8830c73320f5b0bed8236c3fb60b8705538f40416e96153860083674126a0d35059a83cd4116a0c57043b83d3c12be083f071f824fc1082425305d49a96284a767a3207e83c34111a0bdf352c82fc4b0a608a511535e14e14fa60e2ac29c398c1dc20caf39c982ef465420aad05ba95c64b6260b870bea83a941a3e08db05cf9657415766a9304b75ce4e115a1f8d36c958e4e101a094d06a682e44a7f96d93860996c4c1a3e56931770831a415760ebb05dd8236c15b61fdb071d8371c184e0f67043896bb48a260d4cab49df5b4e1266a9304b782a84f2256a93848285e448926) (ReplayFast.packedGroup 4 0x23399f52cda967b4b3d9c9b52cccfa6d4b0fd285e5c1b6e094f06af8337c1dbe43a5053e9468af6976d4b042b85edc169e0b5f04ef82234ea660f5ebea5db52c1752667cb6a5d152c1b9e082f2339942d4a6c5454b860083c24fb16094104f087f8410220a11066485f9c1c2e1f97052b8235c13ae0dd723398304c15420ae107708205c162e0ba904529e14ca3460f0d04468355cf716097506ba8f404164e0f2704538236c15b609db06a383b1c16ce080d0606824341a1a09530be98264af7176b8b04568884ad7170bd50bea82744147609db04239c4cafb17498b062b829dc1e9e095f041f830fc1c7e4673357e82a34c2a5498ba54583d0c15ae0af7055f919cc1aa2768b05d48f5d2ed177a73079f82234533e0bbd1eba82fc496f14a8b8570919ccebe60f0d044682a34c116488b2ef99922cf116088eb245d622c2fae788b85d49fc2ab1177f0b05d49f7ca91170be707ab969cc12ad608b861b8273cece57f0b860083c24d4160dd10418830c41c620f4905db831dc1dee17d704bb83b84126e08a50550822b41d6a0bb528859d694ae320b3706d283a94cc160cb7281983adaa2173d01059383c9c11b60adb06e38309c1e9a0f6305e65982e1b4a0ea5065b9bb8c1d6d6a0ba905969cc1d7e620aa905c22fcc417399905b0831841eb60cdb076d85f6c11b60adb04ed87f6c1c760b8706a38371c3f4e0b3b061382d9c154e3d013df98b904115a)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 68 ||| neg 72 ||| neg 96 ||| neg 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 68 ||| neg 72 ||| neg 96 ||| neg 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 68 ||| neg 72 ||| neg 96 ||| neg 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| neg 124)) (b32 : f 32 = true) (b39 : f 39 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b68 : f 68 = true) (b72 : f 72 = true) (b96 : f 96 = true) (b100 : f 100 = true) (b103 : f 103 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b117 : f 117 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 78, 86, 97, 106, 113, 128, 137, 145, 193, 201, 207, 213, 215, 234, 249] := by
    by_contra hno
    have : (neg 32 ||| pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 68 ||| neg 72 ||| neg 96 ||| neg 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 78 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 137 ||| 2 ^ 145 ||| 2 ^ 193 ||| 2 ^ 201 ||| 2 ^ 207 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 234 ||| 2 ^ 249).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h137 : (2 ^ 137 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h201 : (2 ^ 201 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h234 : (2 ^ 234 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h78, h86, h97, h106, h113, h128, h137, h145, h193, h201, h207, h213, h215, h234, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 234/2=117 by decide, show 234%2=0 by decide] at ek; simp [b117] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

end Packed34Bank.L0Data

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
theorem Packed34Bank.L0Proof : Packed34Bank.R3.H1 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed34Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L0Data.link m sz extraU0 extraU1)
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b117 : CertH5.Sinz.extAssign p w 117 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (117 : Nat) = CertH5.slot 52 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, false, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b32 b39 b43 b48 b53 b56 b64 b68 b72 b96 b100 b103 b106 b107 b117 b124


namespace Packed34Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x4c600c687a341d1837fb034605fe82a3407f8391b877f032341bfa048c05fd8223027f4011a01fc1efde0efc1f0d037e86bf02bf602fc1cfd067e813f023f7007e0fbe83df40e18361b03be01868743436f81a1be050c0b7d0486804307836037c0e0d03068283008370ebe06be815f412f802fb0e060606810343cf8101bc00183fea0ff5073e033ec17e807ea1df50d3e06fae05f409f5053e809f071f601f41ef5077a037afc35e815ea02f50e7a067ac18f809ea08f5007a0fbae0f7407750dba82dd00dd6047c1d7506ba815d025d7805d079d41cea087c007d87ef009d41f7a04740875c00e83f6a07bd0dda05dac07683b6a0db504da00daf87ad03ad40d6a1bbc1ab582ad00ad4396a0cb404b5c1168016a1f35079a039ac3668166a03350e9a069af029a049a82ef40778026b0f1a071a818d43468146b808d070d4186a04340835800d07f543b781fabf81f506f5417aa03d41dd58375036f40baa09d401d5c3da81daa06d50d6a056ac05a839aa0cd5026a046af006a0faa83d540ea80b7b0daa05aa80d541378037b8755035540aaa095401558795039540caa1a540a55f012a0e2a87af408a810ab002a0fca83e540f28372b82e500e543b2a0d9405958265006543d2a0e940695e1a940a95014a83af01af61c940c95024a86af02257004a0f8a82af41e280e2b0d8a058a80c507457e0d140515048a8045078560e140615050a808507057060a020a800541fc80fcb0df205f280af407c83bcbc1bc80bca01e50f720772c15c8397a0cbd025e045ee00bc0ce50472803907d9607641b6501b20eb2f83590159412ca01641f3d83990199438ca0c640f3dc0e78367a0b3d05d201d2c3b48134a033d00d20f52f0752035286a941548054b0e520652874f41a780a7b8129022943e4a07241b25824f02c940278064bfc3a483c7a0d2502920492c02481c7a063d0f120712e06241a250d1e8289008961c240c2502128209028f7800907f14047a1c3c03c5877103714187a05c409c5c03883d8a0ec503620d62c1588058a1cc506620262f810f02314107a00c41f4583d101d14068a1d44003dc1a880a8a094500a20f22c1c880c8a1a4505220122f0fee0e22831141fb80fbb0222042286f7417b83f0b83e101e14370a0b8403dd80e1076141b080b0bf0eee04c2806143d081bbb0742034286a141508050b81770721413ba01dc0c85822107b741dba008406dde1f041add056e83c100b761cdc0cdd026e823701c170d82006e87d741608060b0e82068283d701417c1208020a1e05070203aec0c08140a02050e020602e04040805000286d707fe60ff80b5d03fc86fe00fe780d7077e43aba0df805f9827e007e43df20ef806f9c35f015f202f90e7c067cc1ab809f208f800f9fc3ef01ef207790dbc01bcc3af01af2057904bc00bce1e780e79033c869e029e6055c027904ae871e031e7811e0057410f200781e5d839703ee40f721bb80bb9c07703b720db902dc04dcc03703d720eb9015c0e5cf832e012e4117200b81f3983ce01ce4367203381d39c1a700a720939009c0f1cc1c700c72065d0d2e0d1cf051c052e808e438701873012e021c820e438b8007387f603f640fb21bd80bd980f6077641bb00bb3f062e00ec81b6435b015b3022e016c8736419b009b38236003643eb20f580759821706d6400ba03581d59e0d58055904ac8056079660e581f9d07ce81960696703ce0dce82e7404b038b3062c022c821600167c3f301f3207990dcc05ccc07303b32039d0ece06cee0d98059d02cc806607a6606981a99054c80a60726781260226401321f18099d83c601c6436320b180319c3a301a32051900ce0f0cc143038320c180419ff040c0f4e800643fd01d3b07f403f481a743538153b80fa00a74393a0c9c1de9837a012740bd2089c09e9e009c1f1d00f487ba03c76071c1b1d037482c700c770e8e0d7482ba41a3805d3028e0e74833a409d011d3e00e81f6907b486da02da61d68091d06b48047015a704b400b4878743cd01cd3070e0334869a414d004d3c38d018d204690434030ec00d0143a1fa9010e07d4e07a81c1d0dd482ea00ea61da80da902d404d4fc03503d520ea903540d54c155005521ca906540254e0c1c08a9005487ca03ca607281b29059480ca034a7824a010743c5206281a298207028a404521c280c29c0850105200290fe407e4c07903b920dc809c9f00e40364800743fd81fdb03f60df686b24159019938232003243e920f48074982fb00fb43a921dec0dede01481e49072481920692605ec0a4904f6809207127062400f687bb41f101ddb03760d7682bb00bb7f0e760676813b411d801db0fb600c483db40ed836db82db00db43ada0d6c056d87a203a2435120a88096de016c1e6d014487220322604880889004487c203c2703840d8482c2406103a13068402848242402103c13e0e0806090504839b019b61a6c0a6d01368082070270e3602048202400103fe3063607f881fc437e017e3c07e03be20df102f800f8c3de01de206f10d780578e02f01cf10678813c023c600f01f7107b803b8fc36e016e2046d043601b8c3ae01ae2057104b80036e01701e71073887eb03eb606701a710538809c071c7831c011c410e200701fb183ec01ec4376207ac1badc07603b620db102d804d8c175803621eb00eb1f03580d5882ac40560396301d60ed6832c409601163802c07cc41b5a0f30073186cc02cc406621d300d31e05ac053104d6824c006b601301ead0f18838c018c70d180518808c438601d5b0618021881ab020c7f800c07f441fa21bd00bd180f4077441ba205d009d1c03a03da20ed103680d56c35a015a202d10e680668f0556026880ab411a001a30fa807a881d4436a016a3872b00d443aa20d5005518254079441ca206501a51f052801288314408a010a300280fc883e440f20372382e400e443b2205900991806407a441d220cac04ade06901a91054880a4072460c9004910448802407c470788038886c441620062304560e88834401447e091001110f08802b0384606100a110108870407cb702080408800441e583fc307f003f086f8417c00e5bc07c03bc20de102f004f0c03c0365a1ee107700596e1ae00ae101708238003861f600f6103b00196f874b034b40a5a1b600b6180d8075841ac2092c0561c12c002c21e6100960730c0cc034c21e2d05300716f01300e308318408c000c30fd007d0818b40f40345b86e802e8407421da00a2d808b036840b401343f806803a840d421aa01c2d82a8030b4085a02a0082dc39401942002d02500450c01403e420f2103900d90f05900190874843f981a4302900490804843c401f9b81f30708418421bcc042182f300f34104200201dcdf06e602e6827343f801f8300e603e086f043d981d9b82f000f043b820dc006cd86b30270403821ec00acde0ec006c10d6080b302b061ccc0ccd016083300130704600266803043e801e8303a0046680d000337e094001410fa68690029060f4c074d0da6809002d370e20062080d343a98088306a60420801040a98129bc02983c9a1f8107c00726c0c980f021b8105c001c0e1a4c0a4d0ec080930360605801c4d06260226f826000604109a0e80004d81a006a0415021f8c0f8dc05003902078d06400240c110001021f010dc60180f05c606808140407183b1b04800080878041c000c0382800080438020d8c058d83000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16ed14a44e4a63f3a29298ba987e4a625317bd0619484a614aa1ff89f14c200410ba09fd0bfe82b741a36089b069985acc18e60ab3069882cc42e821e610bc0480a619061f929fe4c5c5418f12fc98ba487e744f9309a904a44ef262e920b1306f985b6c42e2092896e4c24cc3e660ab30699822cc2d66085b04ed8226c436136c997d887cca4d930aad1df887e7411da22c9962485e727993085d05898299479e20d330b45828ac10b61739059c8370c1386093d053e82a0c2f720add041a85c6c3fa626889ca4c2ab46f112949849487e4c101616b306ed4b926562208009b24c24a44c932c010b8d4e926148616431924c2b742e061f929e24c309418892c498ba482c4c1be616db1424c8fc4125130498400859842ec2178097c4cde847ce137898ba482c4c12661f330699822cc103617f304ed8efc43f3a179d18c4ccfc41251218986998a9c27d130be90ff4832a26d131fd3041a49a26116609db0fc94aa2611da32898be987e4a451309290f38825225913093b0fdd4d22610020aad04a4879241ae22089840485e027e1309a707094bc2610360d33068d893447c112b09845987bca6613081b070d8f4261a660cb3068d85b6c2cb621b09484c792412d2179c9084c37c416913e09842e8286c1c3608b306598262c2cb630089104c21742ce60973045985acc13161e5b1804c2ce42e720dc304e1829f44fe3093d056e4efc6155a0ced0fce4cfc611da23f1850e87e4a7be309731d784b7c610021749068d85c6c11360d33045985acc18e617f305598ebc6166217310f488364456a13cf184008217412660d1b0b6d886c414b608b304c585ce41672099906cc85e0466e309d9056e48dc649a221b09eb8c2ab43f392d718fa885e142ef21f79064a85d6262e30d1d0674485c63dda1f929f38c7d242fd208190654499c611f20b350bbc4a9c610b6327186e18270c11060a831a38c217416260a430b218c1c615ba20718fc985c6c5f6308b304ed4dec615da1f9c93d8c5d242dd21ee904944cec61be617f30405834cc116616b3042d85c6c1bb621b1842e82c4c1b8609c3044182a0c55630add1958c310c3f2522b18bb48387279630e1d05ce4b2c610022b310699824cc5a621781044182d845e630dc30b9c8296c766308b304c54acc610022831042e48cc61a66168b0b9c4b4c61002085d04998346c2f020add05b0827642fea0b390f458262c17161733045985acc3e560a5b0bd58ac04430128318b458216c2e72093906e18270c16c20a7d04418864267a30b8b0b5985eaa7ba316a111804b7461c2a1e9914e8820d273a30c6906544a7461456092b0699822cc1a36098b1268824e275a32d51052d4ab467ac20a2a9968c34cc2e66178b05258d346157208789268c21741bfa22909468c5ccc3cd530d1840d8306c1a6617330fd5879ac3e1a1f8c95a8c24a42da2178091a8cb4441a353d51854a831a25aa308b3056d4d5462cb60cb3070d4e54611660a1a94a8c24e41642173890a8c7a543ef13e51870d85e725ca30d330f25820124ca30c010bdd87eec18f6163b049d832ec14760b870bd38350414261ef10f9a82f125f230c01128087d224f2309330bc04ee4615b2386095c8c5c4c57c20d1304898268c6b231f630f29496461002085d0f6c85b6443230add0bc08ba46113636918b5982aca4d230b3b06338af8255230af10f788a40245231ffd056e4f2464bc21e8a9648c5c241951349186998216a4923080104f4820d41456092b0699822cc1266098b059c8ac4612c21f610bc048c462d0635e115804b4461a66081a9a88c5ccc1295251186958370c1966165a9888c28ec1a76163b059d8269c18ce3a1195f08244a54232be106894c8461a360b1b1e08c34cc2e66081b05f58e0461c3a179c9408c358411c217809008caf841b693fe18b2d8bf86106a0cb3069549f861952083119304af862e261e330b198794a7bc308590ba24b78673c20bea9af0cc5842cf125e18b998292a73c31733058d4a7863e9216bb0f5d858ec12760a7b0683832a43d2a0d789970c3504107a08bb065d85c9a69c3163b0493493863d2a0cf89c70c2d4451c30b5506544c38614020a509070c217470c20a4304be8270c1c1a0a5b19b0c22cc1b552361856e8f5861a660d1a96b0c21e418f2168305284e58618f20dc318b0c292c42c31733062d4f9862c7a0be29730c32a43d72097b0f9d8381a54c30d7d041e4c9863e920a7b0b83832a416aa0e049230c24ec3e0d386185218270c17f2085b06998792a5f43163b0b834de862c760a7a93d0c7aac2d36085b0b868948412ea17751ad0c7a0c158525a184008346c11360d330b5987aac1566170d0fba85e0275430801042e85c34161a38a1063e85e0411ea0adc9c50c217412660ab3069985acc3d56085b044d82c3413860dc3063e878f415b92d2192908270a6a43085b04e14948610ba170d058685dd442430c7d056e4f8862d762e218b1d828ea6c43085d0f7e82ff415b92a218418832a2644317490589829b42cda0b9c9a10c5d2410ba0b1304e18370c6b821e3d056e8310c18fa0b0d045685bd4151a0b9d0b36838726b83085d0686831f43fe929c184008217418222e0105428920474821781049982ccc3e660ab3069985ccc116616b3058585a2c3d56085b055585fcc113632811b4085d34180609c306e18c50414ba1e3d0ffa88c026283085d056e829f41a720b3904328296274830801042e830445c0224810bc0824cc3e660ab30699822cc2d66172b0f558216c2fe6089b194085d34180609c306e18ac0411063681056e831f4430323010586822b42de936818ba482c4c1b260b9304944ca062e920d5f048f824a259030c5d055e82d6249030801042e85ed43f6a081f04cf8d00446022701869987aaa76031e990b9c4ac06169a168306e148c062e9a0c0306864b40612060e03041e494061aa217511480c350462030ca9069d82cec3cf52e01840085d24159e1ecf0be785e0412521f331600c22cc2fe53401840085d2412660df30bc082e7c1251) (ReplayFast.packedGroup 6 0xe2c958ac7e34177217391e8ac3044105d2d159d0a822bc5602085b0b2d834cc19660df306958da044c2b0b15041a4e85613723214950ac2d84507132158ba4883947dca0b9d040d8306c1436091b069985ccc116616b306f987eac2e161e6b04c582cac6d021f0d041a836a4122a0b8d13b285ce47ec93ee58b768da041be60d330b458372c1456166b042d820d413860c11041785ce448ca0b389072cdd947ecb3e0504174bd964d8a170c9bb2cc69456c9276584008370414b12b65840085d241616168b06e5828ac2cd6085b0b9c82ce4106a09c312328da042dda0da9048a829641b820b8d0f868fa9410d52465840082fcc2fe61ff30b99822cc1966179b0f99829ac3c861f0d066c85e041b820ac1170285bb4171929a58b9982cca634b0d3310d2c37ac1c393ea58b9982fac1c3936a584008230410b13aa585a8831a2554b1e8b04c585ccc11660bcb04958c7e2494b1f59066c85b64175e17ef0f428322415c61e551d92c26946d3228849992c2004167208c1049c4b4962fde352586f88218c42493925859285c942db20e089092c322415c635f89712cb8142f0136259022832a24c4b17491c12820d42f52368106f9834cc2d36085b1be24e0961c560d2b1812c5ccc19661e9b0b2d8df163d060dc293e2c5ea410693bc5850d8386c123608b3065985acc1316165b059585ce41b8617b9041a4fb163d56081b070689b16151a1f9c9d62c32842f012ac5868483122658b0b87164482d22798b295104004b31616ea17809a62c7d6c2cc524c59f2c82172718b17e104f083502618b0963046c8a7e27e8b39510f794bd16118a1679052c49d16149209490fd283422668b0c0110d48f5163fc20de106a04d5163ce216710b514e5161b4a1f650687859c42e893e458fd28d9125c8b0dab07064d91610021749042e834642e32088f0427824a42f2a0c0906924e116537224d112884c116167608869022c2b8c12aa1e8904d24de16124e32590b1d878cc5db133858fa4824d41aaa09551d6c832a24b0b0a7b06544e6162db20a090f924c6163eda3d7090c2c3004108e288504d2879143fe2098906248350416820cf09642c24ec3e760c4704c388212510b1687042388216148a0aa49f82cfa243e912f058b8985e9c2cce39589d82ccc1418b92b0584c885cc2660b0a3b045d8dce46222163b065d858cc16c609a70b938be627c0b2a051c9c4b81613320b99044a49816174a0e15041a4a81618ba0a3b069d822ec2c760b3b065d8269c18ce172715f0887e412263739068982d8c6f312bf99c9c822ec43520cbb0b93887e26bf3213905a4497e6493209a69cfcc2cf42e8929f9929c830ca63f30895041a487e65a020c5c9f7cc5c4c124e0b270b1d82cec134e0c6715f08d9e43ca52cf986338a8e269f316d9066c8595271f31ed5043285a8c7f7120f9860085c4c168609e10bf0830441a820a3b069d886a42c760b3b06538269c18ce0d0315f08794c2f4636798bb18284a4cf320790fc64e9e615ca0bf6953cc5eec18f6163b065d87e9c2f4e2a10923cc7a644fb13879982482cc250f30b3b04dd4c1e6199a17cc903cca34418b53fb985898216c18b60d330b9985b6c2fb60cd30fc94f6e616460adc96dcc200410ba17b5043a8363253731749058987b9413ca0834975cc20041b1a16c10fc64eae63e460d1504624cae610021749048885c443f1934b98f6c82b642ca938b984318284a51730d150ba24c2e62c8a0bc4905cc30b41a26332905e34dce62e260a3b069d858ec167609a706338794c57c226d8929cc349412c5393986008204417c20d40909cc5eec18f6163b065d87e9c2f4e2a3995f08284a64731749042885aa47bc12c39840085ce412720b21141cc33842f013039972485ce479921799044a4df665c92173893ecc385418f13bd98fc8829e257b30c5d053d879ec1af6163b059d832ec134e0b270b338c36243b30ce51bd44fb6614661e52976cc368c6db309a7068949b661b460d129d6cc5c4c14f60d7b0b1d832ec134e16671fcc8204a71b3093b057d833a261b3083d15f089e627eb3081b15ac87e726eb3394913accb9245e113b598b1d8209a56b3085d058985a6c10b61ec3051e899624ab308e3041e4e5663ca62be105b18244a42b3163b0fd34f9662ffa09fd056e4d96612760ac6932cc5d4c3d053a5992688ba44609132598b898249c164e163b059d8269c18ce2be10f2985d8c12253f9986d18794a5f330d131bccc5e8c1079279984718244a773317550f294ae661bda16d299ccc5a841a71239985758206c43312d99862d8596c2e660cb30b758386c433309ed05ce4fa661ac609e2974cc211c6d330c470b1d824ec3c8e0867100848a667cc21e829e4cc216c44320d331de4492662c7608469c4cc590c18aa1ff8984cc5d24162608ed067687e4c1252164310944ac661626085b110c834cc15da35198b6d87e4a4a3327b10bce4e4662fa6179c948cc7c0c4ed131198589822143faa179d0be98790c3f26179b0b9987b6a4433085b0b2d834cc19660df3070d89ec43f39301993f485e743f3a16ed0576897a24fd3085d040d8386c1a660cb3068d8596c45d20adc92f4c5d2410ba0b131624834cc10b622e9056e85c6c116617f304ed8a12245d317fd0f8182b0a59d316ed16244d3a615da0c830fce8d544158530e9851887aba41d309b51f388304c6ed32b29053d49da62ffa0dc29db4c7f544f622d6904e148da63d1216a49eb4c34cc15e52d699a48837ca6ad32d110bce495a61002085d042d8296c1a6608b304998346c1b561781056e8358413fa17f505864b1a61626178b0f2585b6c19721f930b2182fe27f531f0d069987eaa6f530d3b045d82cec197632a899d4c24ec184d23a98600837843fc20d1f05af87d7c1b2e0d4110d4c28ec1a7608bb0b1d82cec197609a71954c319c2e4e38a89e54cd884135a0d1b168887e7271530c5d0b898c44457c208e30bb18344c107a3b2984d18794a5653163b04d34cca612760da69194c30442ded3d298ba482c4c15da)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xda9044a4cd0e10021749042e82c4c45fa3e0304ae8bc244d06085b062d8296c2cb60d330b99822cc1966093304b58f3c41796176b04c5836ac19d60adb069585ce4167208350fcc85cf42f320b3d0bc0822542d4217a90f5488c043f3a0b9d183c8374c6d0709e306d649a0e2e92085d05898370c1386093d0be985ce4173a1e8b04c585ccc116616eb0495820d42f523b038566827b256071efb048385d6419f13d038fa482d242f761fbb0b1d824ec14f6177b1ce84f80e10021749042e82c4c7fba30f5048c834642e320881069985ce43f661f7306f98242c2d961e8b04c585ccc11661e9b0b39824ac14b6083506e18270c3d0609d30be98590c3f720b15059285cc412520dd1048487da245fb0801042e85ed43f6a1e5d187e8a3f672fa0a5a987ec370c76fa173905c585acc2f563cdc9dbec95f4106a17b90f4187a6c2e6609ab1e6e495f61256397d8459836ac79b9317d840082174162635dd1d9e8324c152620bd045987ccc2ee6098b06d5835ac3ed60ceb0b8d8236c15b61739059c83864477a17b50fda8f372477b0801042e82c4c15ba17030fcc85cf42f320b3d06e185e042cb616d90b50832cc46020d2b041a8234c3e2a22190bb88c1e4617b3e9906d6482f61626092b052d820d43ea60dc29d9ec2174162637dd129e8223c109e095d11ee494f610ba2f0919108ff74547a0d330b458216c2e72093d06e14a8f610ba0b13068d85b6c3f2629b91c22824ac127a303d8459880f6131617389feec217446c230f49beec21741626081f05cf8797447bb1f93187a8b7761a6616da9aeec200410ba0b13146e8d5742f6a1fb5040f82e7c59ba1f930b6d834cc3d563cdd91808267a59bb0c8305768370c40f22db8946ec200410ba0b13048c8223c109e17390b458262c1a6608b30b6d8296c4b39355d842e82c4c5e1232211bce82b743e060dc31c228216c18b60a5b069985ccc11661fab0b6d879ac13161f0d0fc985ce415da173d06c64de7616260d1b0b8d834cc11660a2b042d8276c5372259d90148370a733b085d058987d7411ba0bc30be187f0c10460d9305c98255c2d3e165f06ef859741aba08930b498bcb47c3a368106f982fcc1a6617330b458372c1456166b042d8e3b42e720b3904e1820d448ca30f49f0ec96b411aa3735125a8e3b42e661f8b05258332c3d363cb1067685bb42e92175f070e82e7413520ba9046285dbc69da26ed14b682ce42d16098b0699822cc17360a5b04e18790c18320b95169249bb62e72087904c582ae411661ef9052d8270a69db28ed0f418bcc271db179b16d64a3b61002170b066587a6c118a1e8313b2829641b860a01042d8296c1a6608b30655836ac74a9296d8400826643d32176f0431837c470da2dad0b9982ccc2f0216d90bf78849448db0c8912864e1b610020b9b0bcd834cc2e66172b0f5582ccc2dea0d0d0b5085e02475b170d06e085bd25b5b1e8b062d894d24b5b2d15187a8f4341a661f730b65837ac2e923925070e85fbc173a0c890bd489894106a0e2b12868d4942e66176f06658f6325e5b17490534823242ebe3c8d04568e334191a29cd060c830043e920c5d0b8982d0c4f2a08af04f085f842f0a0d41051d834ec2c760b3b04838791c3d4e1e7b05038319c19522be10f4a82d441b6a3ad50bf6883e43ca616dd0baa87e0c3d721f7894e6c23542f2a08550bf7832244a1a35250bb78b3342e66179b062d8a5d2599b080105b98332c546938cd8ba48cd346e6a17950bb485fbc173a0c8912868a6344b69334d987a834cc126616cb05cd888342fde0c890571894346a4a176f1ac685ccc19960bcb0f4d8f634704a1e83041a8370c54aa0a5b05a4822cc2f76098b0b1d82ce42d0e08470fac829143d493d8d8f4c838543e89358d840087a2c18b626b494c6c27b4113a16eb04f58b6642e660cb306e187a2c1b363b010f414f23610020acd19fa8f03469ea0d3306558f4343f3a09ed0b7585ccc3d1609ab059c8e6d416193d0d860d8386c778a30249286c26d43c6a3f05053d859ec3cf6163b049d82cec134e0c470f438abd2441b33750ba44f0361832279514da87e7410360c1b10da834cc2e660933065582f2c7bea1e45044a4cfd62e923735147a4f7d61002279514da822bc3f3a0a1b10da822cc142a3f5504c585e04494a0b38957ac2b8c2d4a0a1304318291259eb1f7d041e4d3d62e92081b187a8a3d62ed2179c987ac5a2c1456169b042d85ce4106a0dc30bdc87a0a66eb25751cba825a43c862d9904e1495d62f2a17249cbac2364164929758f218270a62eb0c01154887d227ceb0c5d0bdd831ec2c760cbb049387e9c2f4e2be104898ae4419c6083c9c3ac37cc78220bf2983ac236418060b389fdac7e8c10792fb5852285a926f6b0c7106f8823142edd2bb595f08344c2f460da316dacbc14107935b58f2187b0a4b6b35250bb74e6d62d421ff494dac9e54686a08ae90dac246c6e6a16b30595820d24d6b1739059c8270c17321e431e5ac33642f012cb5866c8b892696b08a10bc0492d61bd61feb0699832cc2d16085b0fcd894d26e6b081b050d8386c1a6608b3065982e6c1316165b129ac2ce413860df90f214c4d61be60bf3069985ccc10360beb1e584e8d62e3a0ce8951ac7d14118a1ec10fb84f0d61a660932961ac2da4173934358bb68fd94100236d5041a828ac12560d2b0699822cc1966093305cd8262c2cb61739059c8270c3c860cd90bc082e642ede2ed5864a89b526dab0a15136ac278475ab0c010fa485f841a820a3b069d858ec16760b7b0f3d832a42de23aa49faac2004140231550b998332c17960895170285ce4198a0b8b04e085acc2f56265498aac20043d1609ab0b9c837044cab175f1d2ac7fd41a192a558400830043e920c7104f885bc4198a0ca91702879ec2f020b3b07108de561a760d4093cac5a0c5602085b062d8296c2cb60d330b99822cc19661fab0f358262c1a561f0d041a828541c2a176f158a85db47c0a086306f8820bc2e72169905dc87f142f1a1f870f3a832ec3f8e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c49069985a2c4f420b390b6c896825777081b0fce4ceee10ca17a50fd74f6ee1a662dbb8b4582ce26b770c5d0b8982d0c18460a230f6e8faee1a060e12975dc7a54592136bb8699824cc60913abb860085f04169132bb8b8482d224577085d049e85c0c2e722a3d1c5dc34cc2d1528bb8400821741626176d0ba98f4ec12321e4f0b9c87e4c5bba168a9e9dc217416263edb059c85a2c3d16098b06c5834cc2e6608b30659837cc173616db06658286c13e61f930be18208c12ae087706a785a7c2cbe0ddf06ae8f76c47b6312b17e448f6e43b636809eedc2fdc74f2174910ed824a4155237b5102d4876e10aa1e429f6dc217414fa0df9196d85ce444d6168a996dc20042e92085d058985a64127a356b05e185f0c10460957043b8353c2d3e165f06ef8c06c17ee2f1b1d4d8fe6c12520aa90b768e16c1a6609330bc082e641332176f0f4185d941be2099b045982b2c10da390a9c2dc232c6f6a3a79102dc21b441153f9b840087d241be617f30699822cc11961f330bc08e9e417320999060c87eb42ede08af064a8ded44daa0d2910454ea6e10020a690bca8376419161733059985e0417320999060c85dbc5daa08ae978dc20042e920a010b508f86c11921769113587aac1036179d0baf822b446020a8d11cc4f86e2e9234f90fe5820ac1a6617330b9587aac17e60929067685bb42dea0d0d0baf4c06e1002174914b58e3ac125216ed04d48abac3d06099914f58328469f20c491eb487f2a53d708010bc0824cc16660d330b9982bcc11e633b29575c5a6c3d360d330b9987dcc3f9616f310954e3ae10020df305f985fcc1a661733045982bcc11e6082b0f998d3e42f021ec119d94d5ae10ba307105894e5ae1166171a94b5c5d24119217690f348a9ac155a2c6b18958d57254d71e491fa285e7244d70d3305cd8790a58d709ed0b7585ccc71d9386b840085d2410ba085b062d8296c2cb60d330b99822cc196609330fb9837cc1116178b05a587f2c1bd60d1b0bad85b6c16e60a0b0b858292c19961f2b06ad87bcc13160dab067582b6c1c361739059c8c884123216991ed98ebcc779620b31c25898ac17ee212b0bb485e7462571ead0baf484ae2e9209291a7c826a46765262b840085d2410ba0b130fc98ef243dda08ed0bb4879a42f3a374b062487b045f970cf10bc085e6466e13bcb8ba4836245fe61f2d19c58bd2c2c6e09b70fdb8272469723bc306cc85e6413ae17d70bb2832541be20c190bc28218c3f8a0d8705c3858ec12761fa704a3880425e97384b1ba5c200410ba0b130fc98f3c477921eed05a9823b42ea608550bca83114599a324b052e85cf41bb216a106868d84a6497085d056e89d9412fa1e7d06868da0a709708010ba482e742ed209291a7c85e043d820ac10fd44ae2e5516080099c5c217416260bc30be18208c12ae17b7043b8353c2d3e165f06ef8357474f23c8b0baf4aa2e2e620b3105608d2d27917174904568ded4511608c914e64a22e6d02390b1e584822e18021f49060c827842fc20d41051d834ec2c760b3b0bdd879ec59220b489c85c20041802174904d4823142ede0c1904318d4942fde09e10bf085b641a821781051d826642c7608af06c3832543f892ff3840085d2410ba179d0fce85da4697221f30bdb859746d0216ed067688eb42ebd21f3842e8ef247786173d0b86822da75e708010ba48217416260a810b7385c5c152e08570b2b8795c1c0217010564837243f2634b904a982b74187a0d99049e85cf42f320b3d0bf38fee4142e08ed064a833c4676608e706f885d9458e6170d04cb4b1ce18ba1f2d043187f147df20d8705c3820f42c76093b04718eece3f4e0da7151c4cece1892092506844f6ce162616930f8982f4c10660a55062a87e54173a179d0f968f0cc41663cb3047387ab4132d3cb3842e82ae47a660add04be827646ba63b329059c20042e9216b10f588312416ad3b338ba4824a470a609a915624f4ce10021749042e829742e7a0b3d06ec8278c3e0216a10650824a446020ced04d4831241b593c33840085d2410ba0d8919e982b741bb2173d059e85c043e0216a111808278c7c2533d3842e8297412fa09d91e694d74e10021749045685ab41a1a08a306e085e042dea16b104d885a34462208c5052c4f34e72a608010ba482a042e2e08570f2b838041592091706228359418320997045685ab43ee208a31a9282314142d3953840085d2415722453045685ab41a1a08a306e085e042dea16b104d882a342d1a2f449229c22dc70a708010ba485e0412520b99067687a8c6d052793840085d2410ba0b1313718279411aa3fe311098216c14b6165b1de1834cc11660cb304ae824cc1be61fcb0bad8262c1b560ceb056d8386c2e720b391910824f43f32173d059e85e0419b216d90b5088c046c260bd304198295413c60b9d0bce8f84e12520ced06d64d84e547a3fb90b2a823b4617a33f49109c5d2416260dc304e187f4c6e6a24b51c768c88463c53fe3840085d2410ba0b130bda87ed4173e28fd06e18270c3fa63735125a8e3b463c717330f6d87e4c2ea622b105ce49b8e1002085d05898c5f43d2609930f898cd0c7cc62b010b418216c18b60a5b0b2d834cc2e6608b30659879ac13160d2b0b9c820d412320bb91e7885ed410ea178c9f31c200410ba3da305da85ed43f6a1697050f85e7c1a5e28fd05898270c2fa6397d0ba485fcc12560a1b041a82e74142a176d0b768ec8a7b471749042e82c4c63863bc304e185f4c464617390b458262c1a6608b306f98346c12560a1b056e820d4173a1ee7064787a3c189e0c0f050a85ea42eda3b238494829a4183226d49191c20042e92085d048c8bc2415ba0b9d068d82c6c2e36089b0b76834cc2e6608b30b5985a2c1b960a2b068585fcc15660b39041a824a45c0a17810450832843ed13bc384008217410b60a5b0699822cc1a36098b056e824642e7131c38ba4821743e060dc3042d8316c14b6165b069985ccc11660cb30fd582f2c3cd6098b069587c342e7208350b9e85e642f1a) (ReplayFast.packedGroup 6 0x386e92f7c29844f2539ef86be87df42e0931ef8faa8794a43df1e950b788cbba5ddf0b130fc987a0c2db60d330b4d4cbbe17da0c689177c78c419d13cef8b8987e9c16ce3ed89277c20d410662e169477c82f456dd30ef8ba48596c5b320cb306958386c44de083495b7c5d2412561eeb050d820d4173a17a904f64e5be162627b11e37885be16261f931737c5d2416261fd30be9820d44732226f8bd482e7278df1f130ba98c03c4179246f85e887a8270df0801042e82984775e382f05478263c5b5e0b8e9dd7c200410ba1e370b9b832dc5b5f2f09125782974459e36cf0699824cc1bd632af052d822cc13160dab1c5b4cabe10ba0b1306e18270c6b9e38769257c2174719e385715a38ccbc1b86292f049e89ec42e722b2f9c5d837ca665f085b052d834cc1166093304c5836ac626d292f8ba48217416260dc304e1824f4457617390be987f4c13160b9d0459827b4125627c49c17c200410ba2dcf0bda87ed4103e0b5d04cf88c043d560d3306f989ec44f252dcf97848833a6b9f17530621829f4173a0b3904c5822cc5c2e20bc9b67c21742d16085b1567c2ce414fa09c29167c21744f623b6906f9829f47b7538cf858987c4c15262a4e9067c3004162617850fa8827842fc20d41051d834ec1176163b059d832ec3df6090706c38281c2e4e32f70f8982a4c4a1e2a4f93478370c10b60c5b052d834cc2e6608b30499837cc11160b4b0fe5825ac1a36175b0b6d82dcc1416170b0bb58262c1b560ceb056d89ec42e720b3911de823545e95268f842e82c4c2e061f530ba982b741a360b1b0b8d8226c1a661733045985acc1816168b0515820ac2fe60ab30b9c82ce44f62350f9c25820d24a1f085d0589836f4401e0dc304e187d4c2ea60a7d059c85a2c13160d330459837cc1bd6092b13d8820d4601f2e1705ce4803e1002085d062e8216c14b60d330459824cc13160dab0b9c82ce42d32097d04ec85e0417320dc11180879bc192a083d05c1833e265ef0801042e8eedc4cee085b052d834cc1166093304c5836ac2e720b390b4c8b9dc70ae097d04ec85e0417320dc11180879bc1be20c950bb28218c3f892e77842e829744f252677842e82c4c1b8609c31c3b82974457609930fe98cd0a70ef0b131c128e15c3d0629b9062185a6c4f6f2ddd0fc94eede10ba16e90f748bcdc70ae2eb706e18270c3d060a7d0f4d82ce47d6f17330f454bade1002085d042d8296c1a6608b30499837cc13160dab19408e2de58720b3904be827644d8e2300979bc217414ba0c3d1f1b8216c14b60d330459824cc1be6098b06d58ca04626f2c391ecb82ce27c6f1749042e82c4c1b8609c30581824f45ae217390f5c85a2c15f20d3306f982e6c125209930f214bf5e18021f49062e82c4c1b6e0a4f05cf8324c1abe2207191082b9415d20dd50bc287d4414c209e10bf08350414760d3b045d8ec142c760b3b065d85eec3df6090704d38799c3cf60c670b938af846f2e0dbd0b6e82df414260d230431835bc2eb238570bcc85ce43d16098b0b99822cc19960a5b05628370c18e20b031cbd82d2270af085d056e8ef0c1a360dc30699889ea6f2f0c5d041e883e417060cbd04ca8ae627b2f0801042e87e642e7a3dd10bc04a65e3e9208310baa832a43d2a0db49b4bc5d2416262c970536859b4173e3c7b04ce4b25e544e099f104b4925e18363025070d4a25e2e661e9b0f414825e162620170f8982a4c6c2e33171e3d87e72662f1749058985d4c11a60dc30b2d8f26419660d2b070d8a3d410692e17915885d226c2f0b130b748e85e4f623c9906f982fcc1b860d330b9985d4c10360beb180bc38741339201785898247c43ce1ee91db489ec41be6080b069985acc15d6081b06ed8e79e13da1f9318f3c5f4c133921e78ba48217416262967069985a2c14560aeb040d85a6c10b61f9d0bce8370c138609ed0f4185f4c2f520a5d049e87e4c106a09390f6d837e42e66179b0f214959e6cb21eba9cb3c58ec1b8d29678ba482c4c3f661f7306f98242c11160b4b0b658346c2db61f931ed38d61c2f3a0c1b070d8246c2e660cb30b5985bac2cb60b2b04f68270c2f5236889ed3c20042e92085d058987e7444320c1b050d8246c5e12317b06e18270c2e6608b30b5985f4c13a61fd30b218310c19960bcb04d98262c16560add041a824f42c7a3cc5049c87b841ba20dd90fa08f89c1192091504228e4927c4f17490494822543ed20e2506624a89e10ba0b131b838881c4c8e300705498af1c1a66168b0b4d8216c1b861e83049e829842e712bc78400824cc1a3620c71d638296c1166098b06d58b0e416723ec78b8682c342d4226c786e085e02758f085d06e18270c7e8e08b304cd87a0c127a1e3d161c8cf442e1920c7950a820027e8f085d04c5822ac1b5629fb161c4ad1e10ba0aeb0b75827ac1a6617330659824cc3d160c5b06cd8b0e41b86093d0f414991e2e920b130fce85e74608e16c905498a6e413da0e2b1423c5ccc2dd530478ba482c4c6d0e0d330b6d8d61c3e26175304698ef241b8617691ff04d61e2e920b130fc98b1242fa608330bd48ff8413853687842e8ebec16253a8785898d21c1a66085b16038b21e2ea60dc29a43c5b6c2e920b130fce85e744ef61f93107d8ef226e0f0801042e82c4c2f6a1fb5040f879741c1a1eab04d5836ac1a6617330459837cc3d360a1b052d89ec41b8626590fce4881e5e120ce11ebd4b01e10ba169b042d8336c45320dc29803c21744f623b6906f985fcc1a6608b30b4585cac3d56085b0f9985c6c58720dc314fdc24f415ba0a7d063e8cc942dea0e0c937dc37042e193afb8b4585a6c10b60dc304e185d4c3d0617d3049e87e4c6d922c38907dc5da416a620bd16a882f8a4ef70b130be98374c13863ad106f14f5ee1002081b1784834cc52f5397b975d833e252f70b6113c84c5ee103636bb17844f9ee3d5e1e8505974d9ee2fa61e42933dc27b41a660aea953dc31cc7ac22208913dc5a6c3d053c7b85308bc2258f708cd0fa8832c248f71f9d0bce823b419da)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2329126282c04190229c1067b5ff861b9e1ecf12625bf863ffa0dfd060185d7c132e0d8f045b8a07ab7c30c5d0b8985f743fba0bc306118288c1c4616530f2b87edc18ee094f054f8297c13be1edd062991984bdc21f5f060190b84185d7ee19ea283002bdc34d61343090d842fee54e10faf87ab485c20c2f1e648299482022f092fd058b8611da4d20a170c30041bc21fe106a0828ec2c763f08aa70c30043e0a0885064282a142f5e0caf0617837843fc20d41051d834ec2c760b3b0b5d85d1c1b8e0e270f3d8f9c4a6c21f490f8e92982a6c30a31163d58d8619122108a1b0c384c134e5d618b1d9b586147677a0a6b0c217413d217d50fea89ec42fee0df30bf9830441a6608b30faf830bc2d16085b0b8d85d34459e173913f88370a8cc30da52e305e9863c922fc904b4824a294c30df50416828b410d2081ca130c2a1479927500ae30c2b9416ca0ce50bfb87fbc185e09e9054292184d0c3174d0faf521865e124fa11e6487d7c3d5a247b2fd0c991c75be33bea7d0c300c3ebd77a19c6283002af430d3b134890e828f432be135d05ee862c7636d8add0d168418b96ba18b898244c1a26176305d18794a87430c5d051d822ec2c760cbb04d385c9c9f020d12a2d0c244c1a2608e31fda5a68646520dcea4d0c346c2e360d3304598206c2fe62518af50c2174177a3128a750c2594106976a184008217412320b1906808b582b54308010ba48217413020d810b5887ac415ba16491eb48346a99430a831fe45d2861a36171b0699822cc10363f593450c276c55fd48a18b8182c8c19a550a1842e82c4c1b8609c30ba985c0c1aa61f9d056e8286c10fa08b3299056c8616261f1306418ac641b855321856d87b8ac643085b0b2d834cc19660e1b13645348610ba0b131cff85e74b24226c8bc90c21b42ded5921869987aac10b6170d05868270c2eea0c7d0be98d5aadc431fad0b7b538863f3a2219040d8306c14360dc304e1834cc2e6608b304b58346c2db61f2b0bb5836ac199a0801042e82c4c4a424dc1056e8310c3f260c8306a987b341b9a09c1067a57f06100217490b4885aa42f021f21052451f062e920b130be982da41c394bc1869987aac10b60b0d0b868270c18fa1775175f5370610ba1e3d0b1e87b32cb8308010ba482c4cd5821f130ba987bb41b860c5b052d8f2642e6608b304b482dcc3de60dab052485c3413820cf0b560c20042e9268c1042d8296c1a6608b30fb98b1243de60dab0464826a4161a0a49055083422d183174905898270c677e17d30fc985b6c3db60d330b9982bac17d609ed046483872f6831713042387e9c6b2216a4b9a0c30043e9216410f2082ec42f621fb1043882ca42e520c77042095a043f3a176d05d698502e283170d0f1e8370ac2835c410632829943fae1ed72d20887e4124e163b06e38218c18595a41a1208218cf8820bc515f0885641b0d42418f9a9f10610c620b8ae20c5d5c97020c1905a485eec3f760c7b0b1d824ec1976092704fd82e1caf0276810feb8317454f24f8185d187e8c5b69578190fc87b5c590208650feb9ae0610c617c4a5c0c3064169217bb0fdd831ec2c76093b065d8249c170e498110fc87b5c10ca1fd7064a882fa93030c5d3b4087f5c192a0bc504e282564107a0ba317825da06174a5a00ab40c217410360a1b070d834cc11660cb3068d85b6c1b56165b06e18270cc9021703056e889fc196d6481842e82c4c3f260c43175f878f42e1a0cb6a840c20042e920b130fc987f4c106a1ea9044a824a412e22088a380c5b6c6b0d7b01842e8d21c1a66085b066d8370c13860be306f1858f410fa2ebea680c31f416197501978485e74690e2bbf13bd834cc6d9e355ca480c2c4c2db62c69062a87e4a820339ff136487e741a660af30f55825242d9a170ca300c20f43f460c12ad00cf9d4186d6a0186e382f1c2c76093b0fd38369c57c20913068985e8c6f7d74018f5e8defaa8031749058982ea4131a3bbeac00c2c4c3e263316a400c5d2469122288a800c5d2416261f9d0bce823b419da2c490699831cc10b60b3104e182da42fa6387504944e7fe10360a1b070d834cc11660cb3068d836ac2cb62d20957fc2c4c3f3a2a890bce4f3fe10b6165b110c834cc196608ed0676883fe1c3622c89fbfc20042e922df118bf886c42db609db06ed834cc116616b3063987ccc10163af098bfc20042e92085b0f2d834cc2d66093306f98f7c264ff27010586489fe10ba0b1306e18270c18860c7d0fc982c342ea60dab1ca887e726f7f0c5d1bc289562777f175304f64aefe750e1f9c99dfc217416260dc304e18a46419062ebf0621831f43f262ddd1f624bafe10ba0b13056e8d5ac1a3617d31ab448afe18ba1ffb06d3822e41a260913067e8de62617f163918cf482fe10c60bc49f9fc300415ca3b051c6249cfe18020c5d0f8c8226419320ad705478263c3f1e0a4f060c8ce7c5c7d213f8f818320c55612e3f8fa485c4c171e17851d6f8370c1386355f148c82c0c190608431a3882d44121e0a310682822c464c21f070543858ec12760cbb0483859ec118e086704e382de41952088d0f26826542e3a1e529d6fc200410ba085b052d834cc11660933068d8262c1b5620c7059c8ccbc15ba09d904be85e0416ea230099afcf3142f01235f933c8370a7abf0dc3103c85e326abf1f490b898370c13860b030f818320c1086347113388243c120e0b070f42858ec3e760a7b0b8387e9c11f60905061a82d542eaa0ca90f2985bc42fda0c6899cfc300c171d239f840085d2474b238790b988ac1417222b5098cfc32342f5a2def06018200c3ffa0dfd184f4aa7e14f61e7b06bd858ec16760cbb04d382c9c2cce2fee984fc21741626241f048f8267c1abe0add068d82c6c2e360a61069985ccc11662f090515823ac15d60beb04ed836b43f3a179d1fac8afbc13da17d3170b8234c1069241f8b7487ba4503f085d04cf8ca044c920adc97f7c317415ca2bb493f7c7dec167617c695f7cad643dda216e91f7c5c1448c2086696f7cda5c5fae) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4ea9b088929c410061ffd06fe8300c2ebe0997048f8267c171e0d5f068f8363c116e24d1068d82c6c2e361f1b044d834cc2e6608b3065985acc1b660c7306b982bcc18160b0b0b458312c11960dcb051585cac2cd60aeb040d85a6c10b6095b05ed821cc11e60d0b06458252c3d96082b05f585e6c3eb60c3b0bf98212c18d609db0fa582accf4527e910b7b538a6126a23ef15f0558a63e9a0b30b314c78e478921744bd14c200414ca7fc90fb282d943cde1eef2c149bf842ce209150624820d41412642999d985e0417321e38ac14c30242f2a0c49041a8251412e2259106925ff26100217490589886a481926fe130048d22416d2166906b482b44189208353f6482e7411a609ed11cf917241a8a09711a5a878e28b93080106788225414021ec10b418ef641ba209f90f615fb2616260d4d05a687d343e86095f3a6487e4c2cc60d150b8a879bc108a0b2f0431895d43ea217850f7782b8cdc1174c986198258cd1922591067896326128a0d24b464c20041402097106e882114618940c9840085d241192414934a49cd243d520c490f9092d24173a1f4d04e852d26183a6248b9a4c2004162608353944820cc3f2666490400831243f521f210bc08cecc15821e38b4a4c5d24135217a904a482274e5114149bac483074ec92089d33048bf22ec930b133124893bacc930a710b388d5142f020cd31a7c82a0c14b21e38b124c30042e920b130f54824541b520b150f8a8312412921e6f059787e4c3fe20aad054e85f4c3d861f0d043182c0c3d060b8d0f3a82bd416820d410bd0935c46f7e095904de87c9c114e163b049d87e9c1b4e47a0bac4c5d2416267289046a85ea4122a0b150f8a82e743cde0b2f065c87e4c1a9a0b4d0fa185e147132095f06198c3a410c61f5106319b822e5130801041a9e8241a9a0b4d0fa68330c12be660906ce82ab4f6125df11aa285a8c18921fa9378482824144a178105608a2e2de13080106228342451720a010f4c85942f6131749058987e4c11460c550fca87abc157230e90f77831141b0a0ae3288485aa42ce216790f3782cbc10c61f513704544263f5208c50548879bc10c66e098709883a4174e28790658598262e921e9d13e45e8261802174905898efc4173a176d04d487bb418921f9304519a8043f2a0d09062283884118a0d410f37820842f8208630716580262e920b1337f08d224760a70f124f88365411aa0a550bca879a43f261eef06248792415c64df132b8977c619861e9d0669537c61a4616a305a28384c3c7209a70fac858ec430949f1840083004162608350fb4828543fe208090604945c42f021eef04b182e7416820ae30fa18350418660ba10fc985c541a2a0b2f065c879bc2f0a1ff9043187abc41d21e55174c82692e1e30c010ba482c4c183a176904b482874106a0c490fc98598c1a2a1e6f0422833c410c6257505a087bbc1a820ae306d085e849ae30e130b968ed64134d6571858982e74a2e20a55042a87e4c2ea635b4a8b8c2004162608350fb48234c10120c090fc985e0412c62e050619878e468e20dd8a538d7344e32172718ba98b122a4e308470623858ec127609a704338e84298e3084f3d485d1c6826274b12cd88206c18360a1b070d834cc2e6608b30659824cc19560d1b05b987bcc1b561e73059885cc4eb624bb1044789312976308010ba4824a4c722166915358292418ca0cc106785d6c6100217490b6493cc411025fc0acd8c20042e92179d0fce97ac42d924f31044098a42bd631749058996ac4111e0bc904c9893147d4a0b1aad58c5d2412520b690598831cc14e61673069985ccc11661f7336985d2c61be60bf3069985ccc18e60aeb040d8216c17d60b310b9885e743f3a540123e087b0a9e6317490464934c42f3a1f9d05d485cc418e60a730b39834cc2e6608b30fb9837ccda630cab2968534c62e92081b050d8386c1a6608b3065987dcc3de61e730b9885aa44e894131840085d2410ba46d1048c834641632088f068082204aba2081b060d8286c1c360d330b99822cc19661f7306f985b2c1956175b0b6d820ec17660a4b0f79836ac3ce60b310b9893f4411921e7113a253f462e920b1304948f91416d20d690b348258c54d61ff50f6a8243412ea09512650831e43f2617430619557462e920b130bce8efc44d920d33063982cc416d2092905f98e1d42e6617d30419821cc12960bf90be851b462e920b13314882f2413263211126254b4616e61f2b0f79836acbf215cd1aa688353c2d3e6691041755346b1a216e70b8b99a441bcd58d1a86882864191e66910ffb54346d6a20b8f068f969441b9d5f5186ce820d411a609ecbba8c5d241626328104d487aa4e5220d9cb5a8c5d342ffa09fd0f569ea44f2a208d70b1b85b5cb5420da506329fb84af4217d6bca8dc944cca216e505478207c498a7ee106728346caf420d330437828ac18ca29b8b328d2944131e0a1f2d28dfb84d4a30ce515025294684a224c4b928c2b3c3d9e7fe12128c346c1636171b24d0834cc2e6608b306b982bcc2e561eab040d823cc155617f304ed87e74b3225f91840085d24c72208c90b76826a45f920a490fd28342414020aa10b7a82432c72308010ba4824a412d21e4905248319419e20a0104e087fd4121959918ba482c4c77e23188b8c8d3a442d9e1e7704079fa4615ca21a93bd05ba4618221f76a748c30442cee08f73348dfb8419ca21a8bd48c2e7c1abe322111a889312e5230835041983872c52308010ba482c4c7c5224c5068d82c6c2e36089b16f8834cc2e6608b30b59831cc15d6081b0b4d8216c17d6179b0bf982acc2e627511046482da42da21ed10bce82e742f0208ad2a008ac1413da1ec30f898790aea2317490589824a417520b9105ce91f041c3a1ec30f8987a0ac22316e90f74827a4dfc244112b089d8467a2a0bf6ab08c5d24e4220acf0be78379c2dae36493ff05c84684227c113108c304416ad421186088239af82358110b8d822cc2fe60c110fbb827dc4f6144118ffb9e04618220a76ac08c2004ffc2) (ReplayFast.packedGroup 6 0x9a72b42831741686167b04bd835ec12761f3b065d87b1c1c0e166715f090e142e6a0cb50f9899e149f0b0d03055e822f419f16785862e85c4c16fa0d7d0bbe8284c129a0da331c2c24743ca543858600832c4a6c21fd10f5c828443f827a84b2c2c2d94c50945858532824e2f30b168b04c5834cc11660deb050d8296c173a7e85bed48270abd0b5f1939f48b9245e125c84ab42cf9c419520c3106585ea161af22671050a830d4160661b906e158a1612aa1e89157a5f216a6b21f48ae42c5bb4af720b9d2c1c838746aba657906f55e2163cca65f8ac42d77e41b4a0a610b71833943eca0b6505d68373c1002085d05899241411ba17c30fe18208c2ede17ef0b3882454118a08cb0665834cc2e6609330fb985b2c2de61e8b07158e614c8520834a482c2174a80a2f092f8c9cfa41b3e0b5f06cb832dc3ebe4ea90f778f324af726db904e18370cfaf20b9d0f769316470ee1f95049e8c0f456dd7405867287fdaa80b0801042e824641a3217190bae87d9416ca0d0f0b8782454728a08cb0665834cc2e6616cb0bad87a2c1c560c1b0f1c820d43f2a3bc90b3187e743f121f24aefcd46e43f4a175f05d69dbe4997165f98589826b4bdf2081b2e6c834cc77923c99068d85b6c79525f58af7cc2c4c135a4eb927ac5dbe61b1e5f1939f48b9245e1277b905c78367c16be0d97065b8347c3ebe21a91bc2915e49d523cc936dc8370caf7209c3059782c0c12be08430bc287d44119a60790b1d85aec198e7d7905ce85db43dda0a4d262c87bd42c862bd9187490de67ce22c7abebcc2c4cfb5217d306f5931644d1e657986998db3a8af3080106008217418ba0bf5040683034107a0d41061e82d042f0225910504909e449a20add36dc8270c148636cf069987acc3f66246ea13cc346c1636171b069985ccc11660af3058585a2c1456095b05ed820ac13b66da90624581e63e920a7b0b63832a41a3a0c3104a65dee6135a60d8abdcc5bb4173a0b1336dc8370c13860c830be993162a77308a30b5187c5417326629041a5b6e610020a5b04598262c167237d90f6c85b64778649b98fcc85e02e373086306e2546e6175a5eb8b0dcc596c70d62fe0bf5ccb784fb515eb985af8347ced714eb98f8991b62ed730b1335ac85a4c3e2676d906c79cae414ca4cb8b95cd72e410360d33049989d6499715cb99df8912e499730dcf05c78367cc9730cb711d4512e62e9273e91724960e4173a09a90bd485bb4fc720d3306d982bcc18160c4b0465828ac10b6095b05ed8b9bc106a09c3126887ff41636171b0f8d85ccc11660cb304798212c13b61f4b243496564bad2789910d48365c196e7288bf1cc222c1a3624d11e64918e4ac7330ef06ca988e28c730b1304e1908e42c861fd3062183764492162399c358c3ba8473085d05898270c1b861fd31c3b8adbc127a08b304c58f312b07308010ba482c4c106617d336ec834cc15e60b0b0b45828ac10b6083504e187aa4122a0b15126887ff418920b1b323485ccc140208f306845b766100217490fb98346c49a209c3052d8596c11660cb30f798262c1a560b39041a87aa418920ca106845db66135a1e6506c791b662e920b132e6c85e743f3a7b01041985ea46c422ad1041a573661626081b050d8386c1a6608b306598346c15b6165b1b108378c13a609c2b06cc200cbe324be9213057d66a1421f92b7acc37acfb514f598589826b43cca3c990fce96ea43dda2070b5acc5b8cb2b2175f21ac54d6614f608471b1250d66171e655906cf9d564196e3344baacc3004188223a8b2acc363cdcb20a6506e7565663e920c5d0b898308c1446092306ab831dcd6d21feeb72cd9c64f1320acd2eb4832dc1b9e73e917248bc244352378535009f16415c61eeebe2cc7bbc1b2e4058b62cc36141c094c59858987e4c2db609db0699822cc10b6171b12688db3c1b8622bb1ab550166670a1e6f060087d2418ba171304318384c134e0da70b1d824ec14f60cfb06fd8211c3f4e0b8704538259c19522be10f4488114f5324d71063082bf41a82083d061c827d42fe20d590716826f43f8a0ad30b9a94ba4140a0ce8bd4cc5c4c183a0b1d05ce8794c2eda1eed1de485a542da60d3305818216cb8d20dc30ffe8d5aaf1330c01062e82264153209e7056b82c3c3e1e0ae3378c57c666eb23bf0b78ccce1410c60aa512fc8384ace330c01062e879142ce209152c0c9546411320a9904f382b5c3e1e0ae319c2949c4154955198fa487bbc1b9e0d9f06cb832dc15c66ce939f48de14670a1eed17248bc24173a0c1d3bf487d2418ba0e13048985e8c3e6a1eb504da8af84107a2bd9174c8219c1952093b0f4488114184e0afd0b965606616263bf1040d8306c1a66173305a585b6c19960c451d5c87e4aefd309a70b1d829ec2d0e084706548291446d14be997249cfa612660b330f9982acc1a661733045985acc1456081b042d82fac2fe609db044d89344ff5171e98fa4828ec3c760d3b0b9d858ec12760b3b0f9d8269c188e1e7b04c38244c19520a45049a88da2a5d30e1304d3858ec3f4e2be11e775b3a616261f930b6d8276c1a6608b30b458232c1456095b0f9985d2c106a2e490622998a4118a179904515dda62ce20915046291da618920a25041a56da69cd21fc4b5b4c384c134e163b053d8211c1952095511b4575a618021f49062e829d42cea1e970f9b859bc2dde086305718384c134e163b053d8209c19521e890596539a62fe20d40bb34c260c5731566986d585c32ccd31f49053d833ec19d20ca8b534c7d2414f6084706548255413494269851d858ec15755c69842e87b0c177a0dc2ba34cc69410b554698f5c82de2c8d308010bc08296419421e38b434c7c3417194869858987e4c11461f95062282312ff530dc304e18e5bcfb5216ed05ce55ea616261f9d0bce87bb465115ba984d68d884a1427b00b9d4c5c4c14a65be0b1d4c5ea46d123bc8bed4c2c4c2fa60e1cb6d4c20042e920b1304d4859c43d520a711aa282e74106a178104198d3e43f261e39066982a0c14b1))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ddd33da54dd61b2e6b94b1bac7c5ce2e94375842e8a6e41456092b0695834cc11660cb3068d8a8f41316165b156782b72e2eb091f3b3a8a6e41456092b0699822cc12666564bb3ac21942f4a086f21ca823baf4eb7eb91290569d6b16a4c750fbb8299453720a2b0495834cc116609332632531d6b0ea0a6504328339c16ee0863383a561d65e121f9d265a85e72e0eb0acd3dda8206c1c360d3306598346c2db6165b0b7b99ed610ba77152c2a5eed63f3a179d0bb6932d410ca17a505bb85ddc2dee0ae32ada8296c766279b4aadac2c4c1b86175334605e6d62e92085b052d834cc11660df31624836ac12525b210b86829a43dee1e75295a82a5417e208190ba8838b44fde0c68a95ac7d2419527cd52b62960d4d4020e2ca65ac2c4cb0024c592b0a8b122896b7c853c5ac2e841a8158b584fb8c88414ca2f08b85ac5d24119216c90f6482aa4c22a0da50532821942f4a734105d69be54ceaa177705bb859dc11ee17f7057b837dc19ce0c010fa48317415c608633e6a960d4d46a163b053d833ec1bf608273e4295b5419521f8104aa87a241a3a172d067482bf43c620c38b51ac7d241b0e09a705098384c126a1f350f5a95b145d321fc5065485a64408a1f59069c560d618021f49062e85fc4adaa163b04838269c14260e13049a87cd43d6a1e3315f095b145d323ef904338319c14ce0ca9049d82cec3e761e89102282bec1a760e070b5287df41a8216c5041e85f643f4208bd0f5c833a416f20c1d04bb8cc242f3956d5860087d2414760a7b067d9f2141a820ca90b4487e8412aa3170be6ac30043e9209b50b9a8284c134e0da70b1d824ec14760a7b04139f214170e0ca90fac87a2411d20d390b9685a6418c25b68b3aac7d242e2655550f36825b41ada0bef05b782b8c19120d2d0431837c4104e3967061655556a2aa715524aa87d7af2ab09b51f828dda414254955be2a82172e2ab0ced2710545563e921713056698954bcab17e50ff282054ecab0cef2b2ac31bc10c60df105e28361c2c760847392ac2b8c191216a4b12ac2174c92a7c55b42a8206c1c3677150699832cc1a3616db0b2d9615644fe0adcb42ac21743f3a179d0f769a30479324e95052e9fc52df2b168b04c5834cc116616db050d8296caf5209c2b5cac79bc872a1eeeb9cac7a5c2dde166f21cac32244a1a3524aecac30043e920c5d0f8c82a6413ce168f0f8782c3c10c60df10be28361c170e41958b1d824ec14f61fbb26b253a56b22a0c4304e18316c14b622190b99822cc2dda0ced0f958262c1b5658950faf9b25616be0d1f324a5d2561a2e7895070b592563cde1eef3c4ac30646a4958958400821742e1a0b0d0b7a825f41b820d38bf8addc543f3a179d067692c52ee2b085d050d8386c11660cb306d58596ce2814b15840082174d182085b052d834cc11660cab04c5836ac2e1a0b0d0b9e8ce643fe95915842e8bafc15ba09c31a488346ac22b0b13178487e742f3a1eed238093164ac2b0d330be98d4828c2b085d058987d7411ba0bc306c982e4c12ae17b7043b8353c2d3e165f06ef859741aba08930b499869414c27be50f9697f94dfca1fad303282fdabfcb4fe537f2c29948fc94fe5b3f287eb48bca0bf6b3f2d25948fcb1fad05fb5ef96b9ca43e506d282b94dbca3a78a9f2c2aa412624624a1f2d939485ca0bf736f2d179415526065049887ab48c4945e5840085d2412520df30bf9976941a6608b3187a82bcc2d160dcb05158216c3e662b010b9c82ce4106a2e05044a85e041a8a0ca1062450b961b12399cbe72c2b8cad895ce58ba4823249eca5f6520729939614ca17a53eb282fdab1cb77a104f0828ec62ea163b0bdd82d2281cb49651cce82fdabecb0da524b28e9e29ecb5b6534d25dd961b2a08d51c358270c51760dc2adb2c362415ca399d0bd2926942fde0d4912865f596934a246d0bf75b59615524624a6b2cfc14eacb0ca9058482d22cacb098b06d59e5962e720b391f638200292cb08010ba496c9490ca0d33049982e6c98ca08b30be5824ac14360a5b041a85e74138609690f218792413e60cb306c585ce4596a0b38a632c20043de6098b04a4879242e720b390f608eb1290cb174905798206c5211606584009ee9411661f330f798262c12921e49059c829c475897ba58ba4824ac14360a5b0fce8270c1b8617a9145d820d2bb4b0df3069985a2c2e7238eb059c596961a2609130bb18eca457b169a5989582fda934b08650bd28b4942edd61a5aa92820ba834b08010b9087fd2bd4b0d550f295ba96163a0a32a752c7d242e260a3b069d822ec2c760b3b065d8791c134e1e7b063385c9c19523e7115f0887e412aa0c1306da87d8c2d2a1e52ac52dfb84175a21a8a452c206c14360d330459824cc1be61ef324005bc9610360a1b0699822cc19560dab3d92c7fd416195b258ba485da43cd22a6ab992ca04410015325b6928f9c2c64b08010f2485c3415422cc4b692c79ec16760d3b3f705549619ca652585d68a814fdc17925862e826d47ce20a7b0b3d879ec2c76093b059d8269c164e21f9048988afce8020d12a312d62142dfa175f05c78367c16be0d97065b8347c1b1e1f5f3c429109412be7825053297a12884b50253c12c373cb04b21f93412c5c9c197608bb3f70540962c720a652f8c9cfa45c923cc905d68bc24165e17850fa882334ea895bc5862e82d0c120e0ca704d39d71414261f35174c881143efa4f84bae2c31742e260b43065e8368c1a061f7d0bbe88114188e1647049d832ec10ce0a270f2982c742e5956c5862e85c4c16860a7b0b3d879ec1af6163b049d82cec19760ca704d38311c3d0e166715f08284c10c60cbd06d1829141a061e530fbe83554154940c5862e82d0c136a1e351f38829ec2cf61e7b0b1d824ec16760ca704d38311c3d0e0a130431832f4148a0d030fbe82a92ea8b65450b1d92912ca8b1f49051d829ec2d0e0847049387e9c19523e7115f0830c4196209bb059d82e9ccb0a1eef36dc915e413860843303c529163e920abb0b5d8241c194e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4ddd8fa482b8c1912250d2b6e832a412aa61dd24eec58ec2d0e0a453da0587762f760ca704d38eaeceb8a66dd0f9a8244aadbb56c5154f59b76180275c504aa9c7a412260d410f5a82e84764962dda66e92d7412de0ae33caa8d49299bb1f490b1787ebc192a0df127ae858ec2f760d8705e2859143d0e0b3b0f3d832a47e0a32baa7aec7d2414f6168706548fc142c8a1709196282f1296bb6d5d21ca828baa6bb0c01062e859d42cde0df105165b57615c6595d0f5a82cd4142609a70b1d95a72b2bb1f49109c9e554a4ba09a705d3858ec16760a7b0b438211c3f4e0d4706548af8412aa0b0906da85a94192a0a44a92ec7d241c260a132b62824d43e6a2be106548ba6418ce0b09059d82d242d4a1e8706f882912a0bb0c010fa48317415ee17f704bb82ddc2eee1ef7064a8218c15c6591d368e93274ad3a163b04d38384c14267ce5049a826d43c662be106548ba647df20c67102287a24b78a0b3b0fbe823441a76083d06a0825642fb25468ab4ec7d2414f61687042387e9c16ce0ca915f082554cb0a0da7049d8259cdd4a6f1ca64ec7d243d6a163505098269c1b4e163b049d829ec3f4e0b6704b3832a4de3a0d1d05195bc762e262be115cc8794aae3b0c01062e82b8cb23a0cf90fbc825643cb26d1d0f5c94474f23a17d919705b476100e0e070b1d87cec134e0a67151c5e4763fb2511cac8ec241c1a0e163b049d8eecaa23b1f493e42858ec134e0a130709938a4f9ca2a20ab0ec241c1a0e163b049d829ec3d764378a50ec59443f51721d86008350484d20a10a10ec21743d060add1eb085a6a983b095f05978f9ec3d5e0d9f3c0ec28c418322c7b2eb085aeae03b1f490f949bfb2c03b1f490b89820541c3e4fecb7f6c355ce9294fed8637833bc10c60ae30644837c41832265105a452fb65f4216bab9f6c5c9c197608bb3bd050fb62e920b1317848a9ec84da0d893b7682e7419da17a90f7685bb4e55a4c5904e187f4c188608351fee838ac508e292ebb76c5d2410ba0b13044e935b43e2617d306e9820cc1386085b062d8296c2cb60d330b99822cc1966093304b58346c79e2170b0bb58356c13160dab067582b6c1a560ccd0b9c82ce4106a09150f5490db4195a536d0b9e82cf42f99536d93b28328c2f99436d842e9fab4ad5a332f06d6535b610ba4c591c678db3c1a66093306f987f2c1bd616db3b368270c14fa0b3904c5822cc12567a2cbb36c316c14b6165b0b99822cc19660a0b04c5834ac2e727c6d059c509b6159a6c6cbe36c2c4c8b5a1f92b636c2c4cda5a08b30f99833cc3de61f0b05458262c159608ab06d5833ac2e360b5b056d85ce416722b8b2e568370c10b60c5b0b2d834cc2e660cb306f987f2c2db63cf10505834ace55a0b9d3cd687c4c8b5b1f151a875e6b610ba0b130fc98374c10660835048a9bab4fd5b09e3059e87a8add5b56ad1997918941b5956ad842e82b744eca097d0f6c83434b0720dacb956c5d24113a17a90f7685bb4ac715cad840085d2410ba0b13049e82b743cfa36cf053e82b6413b21ed906998270c2f020df30bc587eac79e20c5b0560837043d8217330505879ac3d36432d0ba985ea47965432d8fd487c54d0d21e82b696c24ac2fd60a5b04ed8270c1b866b4d2496834ccf459492d842e82c4c2d1636cf0b9c824f4cc5a1f130fe985f4c46463876b316c2c4c4d1e1f92bd16da8b4fb520b9cb516c5d24c7520b12b916c20042e92085d048c834642e320c8f04278313c129e0d010440825742eba0d390b4587a2c13160b8b069985ccc116616b30fd9837cc12160cab0b6d82dcc19961f2b0b758356c2ce60a1b052d85eac13860dc32da69eb3414ee0a65055687ab4939a08c929f2527362e920b13049495334819a434d0bc482e742ea61f930fe98590c1ba21f68bd66c5d241b120ae537a6824a4ae9a1f71060c9533410ca17a506878d4942e1d54cd858990334173a175304f687e4c11462b010fe983314554940cd8ba48b1242ed220bcb7a6c5d241192674d2ba6c22b41b1d674d86c798d342dea3a54ada6c5ab41b1d6b4d858982a0c162a36890fc958d362dda7984a1a6c5d242e6256292a008b0d29a9b0801042e9993412320d1904478213c1a72494db7ca9cfd2e29b0cd110f75453612aa0ce8b0a6c206c10b65b74bf26c37cc2fe60d3304598216c2e367b74b326dc2d4e49a0da50572962d4c49a5874b926da834175a744cb126c2c4c152609930fbb8299486e94c4d84c185b4ae89b710d2426831b4149e089f0fcf8277ca819484dbfc685b94151e1f1f054f98dd2ff1b1f49062e85c4cb0ea08650bd29ba3412da0d6d0b278217c17be0b6f05f782b8c19120d2d04138309c144e163b049d832ec2f7609a706938591c421209b50f1a8284cb74209a50fd18b3d2dd1b0c01062e82d0cb11a0899054c85a3c169e09dd05ee82c3c3e1e0ae3064487a94108e0c470b1d824ec194e09a704339e2361a0647a0ac46c7d242e266b0d290687f94102a0c6f06779c95415c60c890423858ec2f7609a71084826d471716b0d862e85c4c18460a230b298355c1bba1f6f0ff79e554ea1b0c891084821ec18f61f3b065d85a9c2f4e35bab886d62d48c1a560d270694834153e5a0d0bfb53836151e5a0d0b3b558362dca5a0d047b518363e3e0df72d06c2994b0e96a0d8f1b836dce6825874a906d5034183e1f9f2c3a8299410ca17a539ca82bdaa81b5a7533fa8c88410360a1b070d834cc11660cb3068d8262c1b56165b04e18357c2e1a4cf5058659fd6c6ea5875043285e94cbe96bf58509824d4134973f5858985a2c13160d3304598286c14b61f9d0bce9c9c41b8565f5b47a8296c2cb622190459832cc2eda0dab070d85e74183a6c950b8682c343cea0bf53a4a90bd467760ae3064485cb4184e093b0f1d9de8285eb086306f8838b4d9eb5d6106e3533d61002085d1d50831f42d420add0b9e834e2d1eb0b1304e18370cceea0d1b0b8d926841a6608b30be98206c13b63928b3bac2b34a6ea7b75a5ba96dd63f3a55b50bce52dd61036) (ReplayFast.packedGroup 6 0xb030b81833e415ba095938d15344e13860dc3042182c0cae3a1f7905f882fb43d720c6929b085dec8227093b0f5d5f84edc06701d3b099384e13c2601cbb09dc84c18326a130657828bc6a4a162eb509c5e1418325212b909c797ce7295213862e85c4c2fc209e13bd09d68c14760d3b0b9d87a5416a2163b059d87cec2d761efb04838361c140e09872ef194d843d721f7906bc82c0c17060dc31fdc85d641a4658e518ba82f1412460c890b225778e13de096f26f1c3224b1c975e3840085d2410ba0b1317849ca8cc046092927b19158c91c61f1329d182e742ed220bd045987ccc2ee6098b06d5835ac3ed60ceb0b8d8236c15b61739059c88ef412fa09d9056c85e041b8223010b7b8365c196e4c1ca471d3164143a0b9d05669c98a81c70a5b37d1822cc2f32203ca7b1c217416267b631aae87c4ccb457b6384008217414ba36cf0699824cc3f561f0d223182274a7464c59052a9be8ccac70c4304e15158e10021749042e82ab4e4c60b9d050e825a42ed24c593c519448c417a1739059c8312411661ec10f9985dcc2e362fcab931c2174113a53a3262c8b66414aa09c306e19e28c70ee093d0b9c5118e173a2c4920668320c1166235f04c585ce416720ac104ec85e02df47085d042d8296c77860d3304598310c1076098b0619879f4167153a3858987c4c2ea608d33bb28ff841b854da399d48219aeb470c01148087d22cb470a55050e8c70c15ba232311988346ae3470dbd041e5468e56060c69056987e0afd4717392f51c2ce42f320b9912c85da8e3e9216bb0f5d858ec12760a7b068389384195172a385899f40c79e2173906998366410b636cf04e18370c56020a8328515e28e2d16098b0699822cc819a28eea851cd5ac3fa63fdca051cc1d411b2168b04c5834cc116620bd163459c8e3f5e0d9904cc89642b6470c01062e825043e320a9904f385a3c169e09dd05ee9308c1b4a492305078f324e04616770bb282c3a924709b9361196f0aa2470af30b7987bcc13e60d330b99822cc19660933068d85c2c1796092b052d882f41b16083504e185ce45c0a303918a05b08e1b126822a611def0c161e08652de183624e0460a0f3411c2b34617e273eb811c7a64fa061738b011c37cc10160d330b598216c1bb609c324968370acf870a31065851f0e2f0a4bc2bde1dcf0cb78716770f5682e3a97870b5106bc5cf0e16860df1043185f141b0e0b870b1d824ec3f4e0aa706d39e2328b8717491c67823b43db236cf05ce82ce41a66098b06f9822cc819a0928a761c5d2411920aa921f68369414ca08650bd29330a95871e351f82859ec3cf6093b059d8311c3d0e2fb4a661c7d242e2679033e8193d0c3cda0d6d052b82edc2c9e085f06fb82dbc10c60df1367a830b29e875743056b9b8f2ae871f4939a182ca418ee1fd7061b9e2542ead7343baa19750cf9061e9f26a1831baba8717f705bb9350e10c66542baa1c387cf9060af6b2a1c7d242e265e430bf282054112e08f70637837c4178a5d6106c35790ef9060ce705bb85ddcac874d830bf88200418021f4905719f354af06163b04d38284c1c2609350f9a87ad457c27ce5174c8319c19522045059d87d641a760d3906a0826641c4217d90bc0835dc43120932abc1c200418020a3b3e42835043eb20e210bec834e41aee099919389760e2f023c35042d5360e3e92171305719f354d46a163b053d8209c3f4e0b673e42832a457c21f5904aa87a2414260d3906d385a6412760b870fe285a543ca60b1d0519999a42c9a172cbe41c7d2418ba171337818308c1446092306ab87b741bba1fef323e858ec14f60847065482554161216a4b781d140ce72a701d0fa49a9f43f5e0df1060c9b5842c7617bb05a485c24860731013bd05f40e2d16098b0699822cc1a3616db052d886c28a077a7d21ee5e40e977a6e03371e9700c2eee0cef0ff78345c3f5e0863266e5b80e18021f4905d885ec43f621fd70bab8375c192a086305e282e1c12761fbb060c82d22b8071f490b899b8f4b00617e50ff282054acaa08f6ac01c30043e920c5d33fe831d43d2e166f057b8218c1be2535d06e390654178d67fdbebe85fdc19ce097705bb8218c192a0ae321fe58ff62f066f1ca1fedb474b23a55fd04da8284c5f1209a6aafec30043e920c5d267e858ec1b0e09a705098384c126a1eb50f198af84ad8a2e991f7c8319c19522045059d87df41a76083d04ac822f43f8a0b790bf887ae42fb20d40a67ec30043e920a3b053d8249c3f4e7c8506548af8412aa1e893dbe8284c1b4e093b05c387f142fe20d410fd083474ccd17b7d86008317412b21e59041e835041512083935345f5f618ba17133b3e8308c1446092306ab87b741bba1f6f06579e554192a0df105e2991f4170e163b049d87eecbf79767dad3e9e9f410c60da326ee5e9f610c60e16ad3edc074d4fb0ae32c3e529f618ba0b430b9a8fc1414f62a9f0b1d8361c194e1fc5055e8340ac8fb0b4306538269c7d75587dbcaa884e4bf7a163b04d38284c3e6a0c89271e57ef618021f49051d829ec108e0ca904aa82c24134a3abb3c5a52ef618021f49062e85c4c3cda0d6d052b82edc2c9e085f05ef837dc16de0bef0f978218c192a0df106168371c178e1fc70b1d824ec19760a3b04238249c1b4e1f870fe2825643cb2083d06a08338c3e12083935fa572f63e9217133c5e9d2f62fca1fe5040a9d95411ed78bd860087d24b67a5e3d0f88832441aae0ce7068b8385c3fce0863064a82b8cb23a1f790b5a8d492b67b0c010fa482ec43f620c770feb830dc2d6e0dd7043183254178a0d8705c385e1c2c76093b059d87e9c1b4e0d6715f09bc743ec60a12af1ed50f4dc7b5d950b3b538f6180221393caa8eaec987a163b04d38284c126a1eb515f08ba6418ce09a5059d82e846f294c3d8600828ec8969543d8fa4831742e26505d31ee8308c144609230fb787fbc195e795506f883254178a0d8705c3858ec12760a7b0fdd9d592d7bb17bb06c382d24194a0bc4b1eed8b7487bb086306d18ceec2cde))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9b069982bcc10366a2aabd5c200410ba179d24d08a9ac10360add0550834cc11ea2790a1d5c36ac175608b30659936ae143609f33155556ae1a664864b2d5c831c9d5545ab842283492f3572c7b0fa894d8418621eb93ad1885443d2a47c305c185d62dd570d8533e153aae2e9a76ab8601928aaad57085b052d8596c1a6608b30659837cc3de60e1b3155da8ac2f3942abb9929a8aaf9570c03106399592d95709ed06ce532ae103648a50699824cc5c9144ab86f985fcc1a6608b3057987ccc5c920948b055c216c14b60d330459824cc1be61ef32b95cb9249001672b8b618216c9a560a5aad95c2324dac96b2b8400821646d4a26faa995c2174173e322111a882b72ba57168b0f559e5929a570d330459824ccca572e492632514ae156620c6bc95c78ec590a173ab495ca6e4e4560a2b2895cf0d4418d612b8ba68247a825716b907025f8aef7420a7aaf15c290c11060adca715da8ac3f4a0c6532e0598ae10ba39ff0bce92f0458916a2bbd3085d22945716393915c5d2416264d4d0f96980ac1c5216e50f8b878dc111e0a8f0f8f82a7c15260993312690dd41b4a7674b015dc8b4c7960c6d062b836dc149e089f04ef8c884b16a2f090572821942f4a0d6f21ca837bac7971f490b8993b0ce8961e6d04b6835b414ae0bb70b278217c17be524b06fb82b942e9278cb05b782194e0462f093011824a49ec67acb045682d7af59708010ba49c98c173a1769050e9e28c98b21739059c8e33c417a0b9904ec822cc3e661780bc65c7914aa960bef06448218c18020c5d06f8830b41b8e0bc70fe3858ec12760cbb051d8209c124e1fbb0fc3824b41a5a0b49047e85cd42f42083d0fe2835641a81554b8ba485e945e1272a33011824a42f2a4f6337258e33c8b861ed93c5182ce2dc970801042e8aa942e720b390f6c85b6470ae093d0fcc9760c1b85524b8ba48299479922f093011824a49ec64562ba25d6c8cebc60da50f6a8599414ca08650bd2939cc191a780b0bab85fdc15ee08f7067385ddc16ee0ae3043185d243e927e0b39459862c2c760a3b053d8249c3f4e0ca915f0829a41426092906d38cec41276097705c383254f6fa1fc4b0c5c30043e3a0d8706e38389c134e0a130f9a826d43c661fc527058207414420e2cb945c300418ba0a952d85858ec1b0e09a70fe28284c1c261699049a87ad4136a1e3315f082af490162e991f7c8319c107a0977059d87df43cb20d3b04d2826241a815b0b860085c4c147608270fd38af8414260da7049d82e1c3e8e0bc70fe285a64901609770f2c825641a820df5060682624b0160e2cbf05c5fc417e24c932705c30043e9256d50b1d8269c14260e13049a8af84f9ca08670633832a412760b3b0f448347415f60d3b0674858c41a81780baf399cfcab01717ed31c285cb2901708013e818ac042d063961069c8216c18b60d330b99824cc2f160a4b055c879e419b21f910bc05cfcecde633bb0ff7830dc1a2e16ef06f88218c8be679550471929f28be759f32eb085eeab3e70b490b8482224ef4217e13ad1828ec2e760a950b1d87cec1b0e0987185c59bcee03a417339099fdcc3ede0c89057192b0cb9e616f121ee9a9f2b9e71713109282d241b4617bb063d8f9d42c760cbb0ff185a1c108e1fa70bd397a9455e97f73b2b9826d43c6a3f05053d859ec2c76093b06538269c188e0c5d05a18322415c609a53caa8244c3efa1fa306815d5ce18ba0ddd1add595ce18ba352506ee9d432b2e70a3b069d858ec167609a735ee8b3e282e70c773c4a87f5abce71f492f2a85c4a9ce717493599826e4fa0633b10494829a4bd666273044b824dc9c256273b80e830043e926fb30f2082ec42f621fb1063b82104186e1fd7060c82d243f763e75049d827ec170e2c8135c05bece3e920c19390994b4ccb661faf04b78322415c656dd065485d442de20bed109282d247a060da30bdd830d493b965b3a969966cc6a4a09eeacd9c7d241be2430338d9c5d4417da3d513bd08b88416f55eb38bab85fdc15ee08f7067387bdc2eee0b7705718218c992662b305f69590ac5671f4924598384c14267ce50f9a8af8419521fa70ba882fc42c760b7b0634522ce3e9209a706d3858ec12760a7b0bbd832a42ea25792bb99c5aec1376163b059d87e9c174e2a38b599c5d24162665d30494837cc17e617f30405834cc2e6608b30b5985a2c1036169b042d82fac2e360ddb04e18370c10860b033c199e8cc2dee08ad3ed482e742ea62398bd19c30043e92503337019a0cc11220c910ff385e5c1a2e0c17060c85e143caa6433a9b092fb416097833842e8e924162568338fa4972f41a5261d2a819c7d24162617130ff282054182a092f06779ef4c173a17d3189a5ef4e10ba0b130ba987e4c3d061643049e85abc1a7272550f4287d64148e304504825974e3e92171305349c64ce97a6e033a699c074c3a77213296993b4c145e78950b1753b4e18325de30bf082784ef421f513ad1828ec2c760b7b10f754b4e18ba171306118288c3fde1f6f3caa9378ae9a717f7057b8339c3dee177705bb825dc192a16f7045682b8c10c6591d368e93d4adea7097d0ffa53d4e12621f510bc29324c3e920b130b89823349a260a3f042d8316c2cb62d99069985ccc19661f1304a987eac1a36175b05d98386c7df21f0d0f3187944173a7313069f85f7c2eda0b530fff82cfc127e173f0bff87cfc17fe08bf06ff832fc3dfe0abf0b5f87afc137e0bbf043f859fc12fe0b7f0fbf99e4c2c7e091d0f2987e9c2cce163b065d82dec1af60ca92bc9c2fc47aa16793862e833fc15fe16ff047f827fc2efe1e3f06bf82e0c3cfe083d053f831fc101a1fbf0bdf830fc1b7e083f0426828343fbd7193844e82874fc2617570bfb82bdc11ee0ce70f7b85ddc16ee09770fa882b8c192a17850b7b822b410c6591d368e9d24c9a264c93a062883a2e9270801042e8216c18b60a5b069985ccc11660cab068d8b1241ab6098b06d58254c7df273131fdc8e3e414ba0b3d069e834e4736a0d0cb989c217418ba) (ReplayFast.packedGroup 6 0x1e9504ca832a43ca6171d05195491ed88e54470530928acb88f0c1105f35b11e14c24a2b3a23c30443dad5447b4239411c14c24a2b2c23c30443f9d68478530928ace08f0c110b675411e9f0e0c1104e7935341b3e6e0723c353e1eab0e0a61251599e1e1822080ea3c3c2c4ccb5609330f9993aec1a6608b3040d8216c13b61f9d2bd48370c2ea6627aaac3c298494560c113cc3c2f3c18324ffab4c3c20041a621731049085f42c30f085b0b2d834cc196620feb743c2c4c16d6085b2d438370c11da0d5306e656a1e10ba0b6b0b4d8216c1b861e830b1e878f417995c8785248e7fc15e616f30f79827cc1a6617330459832cc19560deb068d87cac14b60bab1a1057c1efdc208bb065d85c9c43f223a8b383cde24e64a6b06bd83c2174427e0b12b583c22b4fc0e39ff270354c1ebff60dc2b183c5c4c1af20cf906da87ae42f063b98ba83c21741626081b070d834cc19660d1b0b6d8596c1b86213f04e15041e3d7247c2bf03c7db4443233beb703c58e4f00d4e07842e85e743f3a08ed0676998ac58920d330f5585a6c10b60dc304e187a0c55fe0a5d0f1e87b6c1c1a1733055590692f00f722b0456996ac12661f33275d834cc1166081b345057feef06609c2b7fdc30842eb14ffb85309de8414761e3b069d822ec2c76093b059d832ec2f760b7b04d38799c184e1e7b063385c9cb3f6722b2e0d87d7cb9f559fb8fa4830bc2e9e714d065485c2483f70c5d05728af845fde0b491bcb85df416fa0b2d0fe68284ab5f70da505a4837c4119e0ba506678af8412aa2af4ae7dc5bf49d516cfb857485ba43dd217d513d8837cc2fe6080b0699822cc2d66168b042d85c6c1bb66f7aafbddf6a413396f7baebd82f3c14c277a12c08828ec13860dc310d8858ecf066174f0b5d87d3c2f0a5360aebdc93441b860a61042e85ce4459e27f0a2bdce5ac49a1797b8b849d68ab2f71f330b8d945ea92f70933068d945ee49a2727ab0bdc2994fd36580117248ba4449a14e7b8f56966eaecf70ce52c52559ee94f60cb706cf87d7c171e0d972c12529ee1b9e727b97249c8aaa4f773252715589ee98f609ed0bce85bac2e660c1aa63dc99ec5891747b849082742a8f71749042e82c4c119247bb06998206c10b6179d193882da4143a1f931ab587b6c3f7a173304a5820128f77085d05898346c2db6083b162482b743f26179d2f508cc22bb770b1306f98202c1a6616b3042d8376ce3761f92acddd11ac498a2e9139925c6ee110a164304e1586ee190a4ca0a0ddc2c4c3f261e43044296c829d771749042e82c4c12660b330f99834cc2e6608b30f558206c2d36085b055585fcc13b61f9d0bce82b0c2ea61f93050e824a42dda1e83052e878f4c17741a50706502ee1002085d0bda87ed41c194f3bac0091c02ee77679b06d282f5419aa1ed505328799418ca1fa52a6d87e742f3a723b0b7e8270c10b60a5b0699822cc19560dab2b1d8373cf7b6513ab89dc2bb459d1513b862e8380c120651db0faf82e3c1b2e6825041e558ee1002085d058698dace07608810bae87fd2e4777c3b0ffb87b3ce0760dcebe1ddd0ec1432098f381d82e3ae877783b0f7385a5ce0760d96bc1dd40ec191e0a1f068f9c0eeb5b643daa81dc24c4a3b67bdb27ed87d7c16be58a4a7edd776ce7b658a504a78297cfbb57bdb866b85cdce682446b065b5cf6e189e179f05af90f6ebbb67ddba23599702bbb7632113648c61477e209c30699836cc18961eab1fac98daced42446aa8edc2ed43d1e66db06cf5fb6e3c760d3b049d82cec3e0e0a07209559b6e88d609c3319099702b5b70801042e9336ca00274b132e08220412ba175d279896ac299b709fd0bfe95daaa9b7085d040d8286c1c360d330459832cc3c960d1b06d582a6c2cb609c30f6185bf4147a7b5b05ae98dac14057b5b84008217494b60a19068c82c643dce0cd7064787a3c189e094f0ffb85c3c1a1e0bf907078795417b209853f70828ec1a76163b059d85fec3c8e1e7b0633822e47ce22be106da82a543d8a4ea4a52dc217488d60add06de8367c3ebe0b8f068f832dc16be0d973ff0879bc3dde0ae3062e9fb8414760d3b045d858ec16760cbb04d38319c2e4e2be1230059e6ead56629b04cf9966ab7370801042e824641a321ff70542878e28737168b04c58362c1a6608b30659837cc9b55659b86cf87d7c171e0d8f068f832dc16be0d973f4d9066eaa4a0dcebf4dd2a6c93420a85254d8bc241a36171b0699822cc15e617f3351552a6e2c720a8512689c8aac5370801248d837cc17e617f3069985ccc11660af30b9587aac10364865047987b2c15561f3304a487924c6d61f9d0bce9ac6c88d6671b8b8682c3413820aa10bc05ac6e1002085d0589834642e320d010440825742eba1ff5048685b342dea3d2904198374cd2370b2506845246e1002085d21d598dacced60a19068c82c643dce0cd7064787a3c189e094f06808220412ba175d2f7598facb8366c1b0ffb5706e150a76aab60dc33948836641b26359a8aac837746b05795106e161a090d0b7e93facd45609490f248206c3fe20d330f2585b2cd9d54feb857985bcc3de60d330b99822cc3e560a1b0fce89b242dda16f4b1f5c5d241252486504b4834cc3c920cab162485bcc3de61ff50b99822cc121a1f2b050d87e744d920aed0b7a57bae2f3a2a6b040d8286c3fe20d3304598792c2d960cab0f7982524f64a16fd060187fdce80a6cebbf70878ec12760c473475859c41a1e0bad2bd05a3ae2e9209291f2296c942cd2170f06028383c15c61e5505ec82692aed716853a3859dae10ba6d6b223585e742e1a0b0d0561878f4bcd5636b8400821742f6a1fb504865b5ae10ba0b13223585c34161a09c30561832143c7a5e6b0fce9a8ac151a1753144b85bcabcd70801040d8306c143648a5069985ccc116609330f9587bcc1292632504e085bd284d70b0d056198c943d056c6b85d6929c298d7081b3a35c34cc19561ff4b235d61ac88d717fd04fe92942b0d7085d058985c34161a0c7d2bd585f4c3c86)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8b0699832cc1be6090b04f9824a4ad6e0c09054e87922df6f1f5f04af879bc3dde0d9f0ba89f6dc11b24a5736ab8345492020d3305308b6eafb6f0c5d0b8987abc61d26eab0b5d87aec2c76093b0b838249c3f4e096705828250c1a86083d0f298268c3fda4c4cbb5bc25a4df2d56b78bca830243ed146b79eb4824caf56f0b390b9c87a64ce454ab7846c82ce2e56f0c0104a08235c151e098f05278353c169e5dd6ba5bc200416260b390b9c8792415e60d3304998242c2db61f93052a820d43ed22e051a5a53cde169a55571db455cde966e7756b39bc20d42e2a4fd6bd9bc2ab4c15670373e9b52cde3e9209072b0e858ec18622584be9bd28dc1002453717248df64167209991e5a514de10ba0b13049987ccc15660d33045985acc14560bdb04ed8226c106a0c550fc9823b4150616c306698290c7b714a37842e82c4c2e2a4fd7049c8df6415b21f330559822cc2d6609db044d87e4c15ba1643044199caae06f168b06c5834cc1966093306f9827ccae554fd786cc85ee468e216c2b3ebc7d2414f627e0bdebc2d2c2d9645aab5ebc5d34a1ae6e06b9ebc7d242e260a7b0fd38c7bc19515dd7a06b827a42faa27b10b3b97d5c9eae33b0bcebc20043d3209391e6285ce42f021f410ba096a5c10f20c45046c82ae2edaf0801058987a641c2a08350515838ac12560d330b99822cc12660a4b06658356c131617391e6285e043e8217410562879e41aa6088304515435e2e9a2dc932d55035e14c27f57a75582e3abeaf0a0f341193d5e2e9a0b8ebbabc7d441af157578538824a2ceaf1e99070a85ce42d1632d10f4552d5e3e921f5129b085aec53c2163b06948c982daaf0b95046c8b742eaaf0a6139d45555ef60e0dc2b2abc934414ca7e9b044d9a55e6d222e48a4abdfa142f3971578b5d8d384a4ad61578ba68300c159e082f0ffb85f3c9cf576578ba682b84b83566578baf85d348c297a578b1987d8c12256a57b75587aba94af08d905ca89242a4af0c5d0b5d826ec1776163b059d832ec3f4e0ba715da5915e15c61e893ae28284ab0af174925cb8315410aa09290bf99769411661f3317245be5e2e924b970f34824a42fe644ab045982e243e664c64a5cbd565c9a567d9731cbc7bac14366caabecbc2c4c12560a1b041a8234c1b3955978589828ac15d6081b2fa85665e18066997aa9287b3a932f1f2d0f56833dcd4a23938a0cbc385418ca0b71041a859243f2a0a55068459a5e14c2469785d6973eaf52f1f950fc956a5e3d321744b54bc2a0c2e2a1678b94bc5b84161952978f9982acc75be08b30b599405ad92f17492a4b824a2e92f747b04005525e64e20855042d820d41a66171516248b662e12f1f0905849d68ac12f216104e15025ecb4a1712bf8bc217416260add1ab5958541a35571784008216c14b60d330459824cc1316335eb98bc7d243c760d3b049d82cec15f61e7b18b8832a2ea2f0c0106a09d68c3c760c31068e8e362d22f0c01062e83034101a32e0b08bc2984945669a0bf0bc2224f2f55e1786e18f57c7f52085abb0bc5c4c16860b5128d15185eabce1f2d0f5682ab48dce5816b90bc24cc16661f33069985ccc11660a2b042d82fac2fe609db06e18e5bc13855817aff38373ad02f17130f298368cc7f9501784ed8226c802f0dc33d838270abfcf497b0532965ece4f60d33045982acc1456081b042d85fcc2fd609db0b598370c1386089b3d838e5ba9bcf0a2b1e84834aaabcf0b1324a698b9cea0e5b210fce85e742dda618704e18cefc2fa60bad0fc98276c11661f33253d91b9e16be0cb706cb8367c171e0d1f0faf96942c5cf5f67198487e742f3a2dc928739c39c196e0d9706cf82e3c3ebe0ce505d697c1ae1cf666706e75439ee64a62e12ada9169cd24d5f67a1b382cbc171e0cb733b355d9eda8e0976b3b3d2d9c3d1e6b6736a382bdad6cf436706cf52d9eacce1ee73b338365c86cf670720b39cc9412661f33275d834cc1166081b042d90c9c13b61f9d2bd48370c2e06627aa0b3d169c864e692706998346cf6e97667b6a38339aaccf17853d335999ee4f6394936335e99e10ba774724e39bc9c14ba60a7049882b34c0ce0d1f36d35b19e92f60a652cbd834cc11660a2b040d8216c13b61f9d04e1985ec42dd606785899169ce64a0933059987ccc15664ebb069985ccc116616b3040d8216c2f3609db044d85e741b8678331b3d5b69e14c24a2b05d69dcecc34e45a7bb8a9f9343f3a179d2ada938ac56120a5ab0d3c373c16be46a706e18216cad560d3306d2824cccb8d46a78ba485c0ce54e1f9d2d95989eae54f081b060d8286c12360d330b99822cc2d66093306f985b6c17961ef305959971c1b4a1e49284082522c14f08f706fb92c9c175a5826b793c2174ba4e43270699824cc1a3616db056e9cc9c964f5d470f3b5cc9e94f669273992889fa864f081b042d9349aba4f56273a93823da9a4f68270fce5d49e14c20d1f34939ac1cf6ea3d6130a65a49e1002085b052d895a41a6608b30500823841a360dab1d509dceaac4f60270fce85e748e8e6827042d8296c1a6608b30499837cc9e761ef306d29909c1bee527b05af5909e175a5827293d9971ab04f17f72d285a09e16260dc304e185d4c968d6027842e8206c14360e1b0699822cc19660933068d85b6c1b56165b056e8270c18fa7dc706fb9771c16bd7dc7b6e39671abb8f732505865b71e14c20bad113f83394cb8f7ee10faf959ec760959c78b7b9a71e14c20b0ca4e3c200410ba0919068c8323c189e088104ae85d7414ee178f22c287fdc14c27ee106c7828ec1a76163b059d85aec120e1e7b05038f9c4de4a1f490fce91d1ca6c22c7b0f5c830c419520aa90f4a91f0cc4f616592c00831941a1d774786c49b51cf0227d46a3a3cf3fc11da0dc304e192d1e5dde7347858987c4c2fa624970bce5f51e3fee5d47853093532da8f17ad29235351e18020c5d0f8c8326413ce168f0b2787e3c141e080f048787d44170a0a312b0e899c2dc8f0801049083742ec8f0db50fa485c4c186a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd1b06998232c12b64b5f84519cd7e118a535fbc3785f5ac6bf085d3d8382b742db61edb063e834cc2e661eab05f59347af2bf085d058999e7cd4be27b106f982fcc67625dbb069985cccc65e0aeb040d85e6c14ba09ed18f38790ad4bf08010b1b826dc3f6e0901055b9117cb8bf632f10d885b6c1a66172b0f5594fba88bf085d0589878f4110609d70bc295e7c1a6616db0fc99e0cc3da60bd7320f94d82af3f1eab228f59e7e16260d1b0b8d834cc11660aeb040d8276c73cd639f99df9167c1a36171b0699822cc1456081b04ed885ba8b3f085d058991a7c3f2621b10fe985f4c1886734715b785e743c7a08b325ba85aac1b5660baa34fc5d242db61edb069985ccc15d6081b05f585e743f3a532f04f65b27eda8e5767057b859dc2eae4b66a24fc20042e920b130b8b8215c3cae0e010b8082b241b92791f0fc985b6c3db609db069985ccc1166172b0f558206c17d6171b042e9547c6ad653ef063e9347e1c1a0a8d2fbd5547e10ba1e3d228fc29842e19791f858987b4c2fa60c430b218205cd43e0d1b058d834cc2e661eab05758206c1556099d04f682a348ddd6a1f842e82b745232088305cb85f9c3d0a641f2a0f85e7414c24b74aa0fc2ba4a6c1641f8b8985aec3d76163b049d87e9c12ce1e5304ca9a05a803f09d3043e8d5aabfdf0c110bab5bfbece360800a7f7c59dc14620c1925ab59fbe152e0b37060f8367c139e42ab060882bdaa7df085d056e85bd418fa0e0caef7d0eacc8d6773aa6f7c2c4c3e26175332f7c790c158545ef858987c4c2fa635a0b4f7c20042e9216b10f588592416ad41ef84ba83832fddf0d1b044d834cc2d660ab32e9555bbe2e660beb3ed451bbe3fea0e0cbd77c21742f3a49a1050d82b741166167d172250bbe3ed209290b7687ea2d9df2be13183533be10021f6d04ba87e7410360c1b050d834cc2e6608b30499825ac2ed60dab0666827341c1a170d0fa085c842f01476f840085d24156216b10f58826c43ece08d70b1b82cdc136e1fb722b782d5c3d5a656f8530829228adf0c19293782984ef420c11051d834ece7da16d70b1d82cec120e1e4706538269c3cf60c6729d75e9be1b865e17062d831442e660bb2a937cac0418b61733066582b947c0a16d724379e1bc2fae0e152d4b5e1be1be2086321ca917ca90df17a50432820dc6a4a17d6a037c2984ef420c11051d85b5c2c7617bb2dd785f5c2eca6baeadd7c2194e0456baf86f88218c872a59f2a9d7c275cf95e178505728af8471521f49062e85c4c16865aaf262c87b4c3ca6099506d1836d414260d95047182b8c1a06083706c182af481460cf91c7082f5ab55f17a50432820dc2fae52af86f88325410c65972be57c5d2416261f13064182bb41b860b9d042d8316c1a6617330fd5837ac17661e6b0f868387446be2eb9046483142ee5f0c83057688d7ace5f085b0b2d834cc19660deb06958b85c1069532f84649f6a2c65f1e83210e8bbbc3d360c43304b534be100217490488834441a61452f856e8220c1b323960b497d78bc4f61492f864282a142e9d512f8476833b43f260a550494578be1be617f30405834cc116616b3042d85c6c1bb64f36b517c3664110609390b6185be418f1422f852d8370cbc5609c2b617c21b487294c2f8fcb87adc6442081b050d8246c1a6608b30b59824cc13960b2b32d593a82ff9f085d0521837e43df20add06cc831e479220938bde7c217416260df30bf98202c1a6608b30b598216cb39e171b06ed82b64ab9f1f93056e8590c110616c2ace7c5a2c1456085b339b824e2a39f6e211a925873e3e5a3524a0e7c2094ed9e0b4d3cc79185cc22d76cfa6c78257c3ebe6b4f230b9addcb9ee174904dc87d44fd1e08c90bca82984fd46647704c582b4411662c7b2b0e824ac2d761ebb06dd820d42c76093b0f9d8285414f608070fd385dec13f6096705a38af84949d6b4f85309fa8c2d161e8b04c5834cc2e6608b30bc585b6c1496092b3b2782cbc2dee77a104f085f8414760d3b0b1d82cec2d761efb04838281cf355764f858987a64daae2605055c87e54c3761f92a527c2c4c2e260db53183836542d32404f0f5c87abc3ef208d90bc1824e453a21e530b45820d43da60d33068a8d462809f0c010fa485c4c16aa175506548794c3fda17830b69831a413466ffaa5c7c22d4156a0a35069a87d9416ca0ae524c79663a9b1f174d35eb996ac440e7216a2c7c5d042ca1798fa94b996aab31f16f734c7c29849d55498fa30b9d95c1a9a0b4d204792bdafd1f17490494859c4122a4c8f38fb82e642f322591059c892442d161e8b0fca834cc2e663bc905d98282c94394c8f85898b9243ec209330f99834cc11660db30605828ac13b616513d875023e3ebe095f0f3787bbc1b3e6b772e7b87d4414c24b0ebd87c7ea4106a1eed3d4b52c3e2e927ff70554824a42f2a0c093287832c415a230e9323b92adaca1f16bb0f5d858ec12760807049387e9c1a0e1eb9057c9703c2e72168b04c58362cc8ee0d330459832cc3f6616cb0495827cc1ba20835062485b64b1915c0f862e85c4c2d320b990bcc833e44b220b830bc189244107a1e53068a836f43da6356abffbc5d243e920c5d0b8992cdc8dee16bb0b1d829ec100e09270fd3832a43d720a690494859c4122a71f70b4c833e417061783041e8794c1286171d05b18f3bae3ef17390f458262c1b1617330459832cc1996092b04f991da42e8946f78fa4832c4a6c20c31173052bdedf6e095f0f3787bbc1b3e70f72e7bc2cbc3d326d5728bb859c414c208010b9c99d5c2d164d7706c55c3de18020c5d0fa895cdc966e1f790b5e87f04e43a17590fe8827ec82262c7aadbbc362c2e716b7786f985fcc1a6608b30b4587ccc6fb22e492f515b5de92ee6c58a6bbc34cc196617910499827cc2f020a0906245a5defdb6497785828250c147151778400838543d326d57393b9eadcceae168b0f45991dc1a6617330fd982ecc61c20dd0b93bcb9243ec209330f99834cc11660db306258212c14a234d0b23bc5d242d16) (ReplayFast.packedGroup 6 0x85d042d8316c14b6165b069985ccc11660cb306f58346c3e560dab070d82b742cfa0e0d0b7a823b4602db421842e82c4c14baebc1601087c4c2e060dc3062d8596c2e660cb30bed8386d2d02ef815600827a411ce0ae50436b780380430b1357e08270c13a61f930f6dbbf062e6634c4d7e0c2c4c10b60c5b0b2d834cc2e660cb30b6d85bac1c361f9306e98267413da177557c07af063e060d751eaf72f06100217490589af104156216b10f58826c41b621f67046b858dc166e09b70fdb824043e020cc904e4a350415d209e906f485b541baa0b570572bfd053982c6c13a838a4643e060d75042d8316c14b60d330b99822cc2db60ccb064d8356c13660dab0fc985c341ba616e104ce87db4f4de5a9706cc82a8c3e79c6c1e56082c4c1b8609c304418274cf2be27b72d4372b061626085b062d8596c1a661733065985b6c2dd60e1b0fc98374c7606099cce60c2175f702d8c104e18216c18b6e8c1069985ccc1a361f2b056e859f41c1a0acd0b7a7630610ba401f05897a30610ba085b062d834cc2e660d1b06658356c15ba167d20f782eb496bdff41858987c4d1902b341042d8296c1a6608b30b658346c2eb6098b63a079d0615ba167d34e371d0756820a61060885b5c10ba170d0b9e85ce35683085d056e879f41a4a1e62d9a0c217416260dc304e18320c2ea61703043e82b741a360d33040da9e05f802099cc6a0c21741626d64106e18270c677e09d3043eba5042e060a83056e8f584864de941858987e4c6ad616db0441834ccb50e469ec8a0c21741626ee410fc98d5ac2db61e3d069987aac2e19ee41858985d4d190217030fce8e7fde101d64185898216c14b6165b0699822cc196616db0f79834ac1c3669ef0bce82b941ba61f934b40820d410da0d951f028298470d616d6de20fa105a882085b0b2d888641a660cb32c0091c047ca1d441842e8370c138633bf043ea5e046612088305419fc5c2f39e841842e82c4c2dd227b11db485fcc101609d3043e822cc2d663c990b8d8376c64920dc2cfc0c2b352701ef818476922835f03085b052d834cc11660cab06d591bbb2f03494d230b9b27b4f03085b374382a0c1b85fb81842e82c4c3d560dab0699822cc1a3616db052d82b74cac61f92c9c0c20042e920b132dff87c4dd6020ab10b5887ac413621f67046b858dc166e09b70fdb8240413928c8156408370c10b60c5b052d8596c1a6617330459832cc2d960deb066587bcc13160e1b4e40a5a0565020b53046285f5c3ecac6810bce82ba413d20bad3c3782d5b2d030b1306ea8234c3f39c681842eaca04193a69ef0572821b414c2170d0b9e85ce47c0a16d6d940c7e747f7209e90b6a85c8c16ae17250beb82b94d85e0836ce40ee20415da3016d640c5c0c1906b880c640c2c4c3d560dab0699822cc14360a5b06e1bb0042ea6099cdc40c2c4dbe02f0810bce87e742ea6746906e17c20610360c1b070d834cc2e660cb3068d87cac2cb653ef04e177c0616260ae904f48375416ae0ae50436a080552020b13062d8596c2e660cb306658386c133a0b5339af7ac061626ac010b74827a41baa3a17040085d2416260e11048885c442ece16e70b8b82a5c10ae1e5707008239c15ca086d3b97b1805bc02990106d5822cc14360a5b16438267332030b134080aa4061b8609c30ba98267410360c1b069985ccc1a361f2b29f76040618b617330f95a7003bc03085d0b818370c14b608b304c5836ac14c2170d0b9e85ce47c0a0de6e300c2174193af2010b818370c14b63fb90459834f41b56451ef900e08043d560dab0699822cc1bd60a5b3f4260806e8d2fc01f600834cc2e569c018b7a9147bd8030deb3f426b007180275071bd863007480246172c0092534d93e33090fce6900610021749070083724dffe179d040d8306c14360e1b069985ccc11660cb3068d87cac1b56165b06e18270c2e0653eeb7ffddffc634a081abbffc2c4c3f3a1753046999cbc1b855bff8ba482c4c95be085b062d8296c2cb61e5b069985ccc11660cb30b5987ecc3ee60df30bc58792c169616cb065587eac1a3616db041d82dcc2e160a4b066582f2c3cd616eb06ad826cc3de6098b06d5834ac1c3609730fc987b4cfcfe537f347f85e743f3a09ed056491c02d1ff0801042e827a44f620e110bb385b9c2e2e0a97042b8795c2e0208e70436969441bce0a6105869bd4c1671537f840085d2410ba0ab10b58826c43ece08d70b1b82cdc136e1fb70664827b43f3a0dd53b6f8228c73f20aa2bf3fc20042e92085d2f1f9e6fc156216b10f58826c42f921f67046b858dc166e09b70fdb87c0480fe16d52c3f830cc18860add0ffa835d41c19587f842e83274edbe1f0d06c6834f41145407f858985c4c2f3a69ef060e820cc15ca086d041a85c94142a0837064482b8c4a1a5cf304f885bc49c7a17a306d187f34d22e1e5326d1824b2f37f6bdf040085d2410ba0b130708824441a220b110b8885d9c2dce1717054b8215c3cae0e010b8082b241b9232b90bc68e2642eda0d75040b82b741886413f0bce934bc1066083505d682854d67e6f3f053c8385418b20cf1057082522de7f085d044a82984161a09490f24825f4128a691ab59fc7d2411ce0e09057283064f0de0a17070a85f9c927e091706448795413c217e1136a834a4ea2d493f842e822943db2097d394b504fe2daa0c9d0619578fe10021749042e87c0c2d060add04519ef7c15020e110bb385b9c2e2e0a97042b8795c1c021701056483724cfbe0ae904f485b541baa08e70fb882b9410da0e093c378285c118a0ac506229acac3db208a4b3efc7e74151a451ebdefc32e4a7be6bdf93d8888648e02179ca9efc20042e920b13055885ac413621f67046b858dc166e09b70fdb82724edbe69ef0bce87e7410da08332a0082a348ede20e134c35db7e15d209e906ea82d5c118a0ae5043694d7a95bf08010ba48370c1386449f31cf82ba42dd21ee904f483754f2be692f3a838a464156216b104d887d9c11ae1637059b826dc3f6e0b570572821b4c6be)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f64eba8c5d24162695510b6482f241526099379a8b6d4610b6165b0699832cc1bd60e1b1c087cd4610ba09c31580bb545c6a3179d040d8286c1a6608b3068d836ac9a020adcf6a8c86941a661eab05758206c3f3a7a7504f66554616262dc91fbf8cc243f3a179d64a88370cab6a175338aa998ab92a30801042e82c4c10b60c5b052d8f3fc1a661733045987ecc2f161e4b068d9c4ec14961f2b06d582b754e420b0d0b86831f412fa17f506e085b043cf208790ba982ae4a8f609d10402629462e92085d058982984ee2a32210fce85e75f0a2088363488370c17ca085b062d8296c62fe0d330b99822cce2760bb30525836ad80a2170cfc28c5d2410ba0b13482882f241326746906e1878f42e1a31a50f5564146d60edf9106999853380a3173d047a879e417520a50efc8dc4ed2f019f918bd282194985daf918ba482174162616e378c8829b42cda1f970f5b8324c3d26099d040d8306c14360e1b069985ccc11660cb304998346c17361e9b0f79836ac2cb69991044283214150a1fd50be7b964414ba0a61042e85c343c7a65eef2c8c217415ba0a61060882c3413ee0c7d21356664610ba09c3053082c34ee2a2120f8c8c5d241626f3110b7287b9413ca0be5058b87c5c146e1e3705478307c3e3e0a9f0b6482f25f9220c857048aaa454d236e91056771a4610ba088306e18e58414b6173d0459959a35523085d4b88829848a5e085d65888270c18fa0a7d438882c3305233adf15807f24610ba1e2f7b88b82443eee0ae50fd68f814159e22074b88b4245ae223adf056e8370c13860c7d053ea1c441c1a0b0d05468831c133a56ef059974246163e0acd18cf7824613d208350515824ac1a6608b3049987bcc1b56732504a49bfbc3c91f711854295494159dd7119d6f8a4632e23089b3f7785acc8a55c7118451823130e231eab0bd5834cc2d66093305c58831c1671cb11842d944ac5d6df311842eb64843e0a0885064282a142d0a1fd5056a8275537c20a5d061ea54442e2e16370b6783045dfc208f6ca88ff0441bce16d704e7830bc17ce1fcf0f6b8203c925e891177f0879db12230c5d0572830643f5a0a613bd085f8414761e3b069d822ece7da163b049d82cec1976083d0bdd82dec134e1e6706138319c11c62be10509aa844179e9a11a0fd9c534fc2daa118b89835d46032170d0f558368c1a661e5305cd85b6c3da641bafe08c30452822b4114608bbf8415ee17576208630462ece0a9762086d04615620b376208650462dce08d777f0859db88230ce55ff0a60442fee0ce73292660471022efe107088795cca498811840087c04d3de0af304f9834cc19660a61065582eacf649bfe1842b826dc1beeefe1d4f0834cc1036085b0fcea9f846232773b275d9cc934fc30b130f89937bd9bc2179b14d29cc9337c30b135c7087c4de3c2a3e1070885d9c2dce1717487078f863f5a2bf8d1f0c29857bc216d76cf0b73837bc30c117cf0b37842eae0ce76a7073786100217496cf087ac4139269ef15358387415e60d3306f57e7862c6e08f76cf0d77bd53c255ab1c3a6a78612660df33992977bbe3c308010ba48217415da34e9064187e7410360c1b050d834cc2e6608b3049982d2c2d960d1b05d985c2c19961e6b06ad85f6c1b560add195c8334c18fa087d053e82c341c1a41ef186882dd42d460c5106648c8e42f020c45069082293b9c309cf05f387b5c101e0bcf0f3b924bcf03a1f4eea70c30443dee0df7057b835dc12ee167749906e38790c29c617db0bc3842e2e163743b0823dbe1c380e1070885b9d21c30a97042b8795d81c3552506f360387bec216d743b0879dbbec3f7610fb38235c166e09b70fdb95493eec3876106fb82bdc19ce17f705d6859dcb4a18761da3082c4bf6c30d8933c39c11c18328b6106088379de6c18b6186088273be6c31f490608bd5842dae0be70fe7924bc1a520aa90f4a933bdd2c22c49136a834cc2eda2bbafab0c3004182209e10bf082f9c3f9e1f4f3ad183504fc2e0a3105aa9cc5bd2c308010ba4821741626179d24d08206c18360a1b070d82b741a6617330459832cc3f660df3048582d2c2db6083b05b98282c2e160ccb06ad826cc1b56165b0fc99acac11460c43061982b0c14c6167d3d7787a34188a0b0d05ba87d142dc26e4704788348485dd9c61855885d9c3dae0c11058985d5d68c3f861399287ccc9d7608b3175f8276c6561f861842e9dcecbbde2ebf063e8c9fc1be5c861842e82c4d0642cda1042d8316c14b6165b069985ccc11660cb3049987dcc1be60b4b0b658346c2db6170b066587cac1ab61ef306d58386c15ba1f93359587e742f3a0a1d5d90b0a8555420c01062eaca843e320899064c8279c11ae164f050787e3c121e42ab27f77368610ba0b135cd08d5ac3f262eef0b6d82b0c1a660c7d0f559a71b7343c9a106998206c2d3645ef0bce7268610ba09330fb9837cc169616cb068d820ec15ba0c43061982b0c8bde0a1d058187a6c13361733045985bcc13560c1b0f8582b2c11560b5b0fce9acad7642c2a17950aaa8615621ed7215597fbbe5434d475950f72843ece0be72155a8a8618220ce6e150c58dc2d9e42ab5e50c304411eddca1b3f7bd284136e1fcf2155a328618220df6fa50fe284196a0c1934f790aac2fee1e7705d69e493f14398a134f7830442dad98a1840085d24125242ab0554833b4135208a30562821154e420a0105a0838242e4a0bad5790b3c842fedaf21f390b3c86182209e1066787d3c3caa70973a8b79c86b4a21e76d390c20042f0216f50bfa8383376430e110bb385b9c2e2e0a97042b8205c2fce0de705cba4c8614625325163d8f884fdc183218589b63056a420ac30f418bbbc3d360dd30b998306c2f39b52185898216c2cb60d33065985b6c1c361f9306e985e73b24308010ba4821753f02cbc1054083844122217110bb385b9c2e2e0a97042b8795c1c0217010564837256842a6217dc0b63041386085b06998346dce81a621842e82c4c3e26772f65108270c10fa0add77e082c6b9443) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c35e1861c261b125c474c689c11c1822eb09861787b5c3f9e8308c584c2d7d6611f3098601af0c366135525418487b3c150a099f6184e942416258309e684af0c42dfa4e7b0601879dc3f5a3f3ee684fd424150a0dcefa84c29841b9e722b40049b884b9f5a509accb902ec3d560dab0699822cc2db60a1b052d85e743f3a0dc304e185f4c5251910984008217417020a19048c834643dce1f57066b8323c3d1e0c4f04a7b5824150aaa08eb04fa8243e5afa090ffb82984b9f6722afd04e682414ee1ead06c76682611cae3e0f504f0825541355250ffb72826147608bb0b1d832ec134e172710fc82eb443b1c2098b1c82a15b812bc098ba68363bb813c409053bb90241b4a17a5043285c3c1a1e0c190fd68d493c813c00906018363b88130a65053090e6cb735b809870a87a65bfe20878f404c346c2e360d3304598312c1456084b04ed9d93bc013081b68f89d41b8013494d049c60026caae4616fff8c26d4fc563e70eff8c312c14960d330b998346c2db60c5b11b86dfc62fe6457b19d865fc61626cbf1068d82c6c2e360d330b99822cc1896094b04edb09c397e30b131268bb7c411aa0c556ef882a0c11061f931ab587b6c6a22d070eef8c59e462c2a770f6f8c2175ff620add70388312c14960d330b9985b6c1c560c5b5878617c6155a4cab4038822cc2fe60c2b0bf58276dd0e2de717e38af1c3a3e33d611268647c615064ca10b3c8266414a181f185329ecdbfde3085d041a8924414560e2b0495834ac15b20d330b99822cc19660d1b05258262c2cb6d870fd78c2c4c3f2616db04ed834cc1166168b06258216c2e366a2f53b882c4c19aa0855062a87e4c6ad616db0f6d82b641a6617330b45821cc12960939059c836e4e92ed070e278c5c4c14f60d7b0b1d832ec134e88f0f478c2ab41136695772d8623c62cce2be168d86c3c610ba0b13041abfec42e2a55cee078c5d241c2a1e9976389b55cedae0855062ab1dc54ee20a833674859c410925da5049469dc6ff9e16c2e3b8c296cae2e08b30fb0880f3b6e308010ba482c4c1972ad71041a8215418aa09290fc9859c43dda88710fd4827cc2ca20cb30fb082b04b6edad718ba482c4c1a2a09150fc9824a471320a1d0b3498e5ce06e0b713a5bb01c48d6e2e48f4b8c5e54fd1da9718589838543d32764f123c820d4994208796f3887e4ca802083306ce6f9c615821650ef38c5d241626e87106ce820cc2ed21654fb38c5d2494ae0b95046c85c54162a7bcf2ce7824a41a660c093deb669c62e920b130b8a82c543f260929050e9615ba4e3bc7106ce88d4449a1a271870a9e75b84e33899354b87e4bf8e31f95170b6f1c613d280711ca883673d8e30d1b0b8d87c6c11360d330459832cc2d66168b06258232c10961f4b05599e75bb0e36a2f056e661c6633e1e2ef438c5d24a25e0b12e438d26e415b98871840087ea48b1e0948e838c290c15b217f8f038c366411060a78e038c27a42c9180718f99994abff630ad905218b944b39d9fb19cf783173df630c950f376bec6183eaeb0e7d8c5c4c3ca673d71d1a6dec6172a2615364b65ec63e5a5a50f3d8c32a4fc2e0d1d43d8c2d5445ddfbb18f56a6ec377631f2d3710a6ec7786216fd04fe85ff4498a0d1b058d85c6c1a661733045982bcc16160c4b051587aac15d6081b042d823cc15560beb0bf9ad2c3ab6308350f7c831e3cb630d1b0b8d8226c1a6608b30b5982bcc2fe60ab324006a6c6100217490499837ccaeae1780e8d8cd644182591b18bca824a3c3630df30bf98202c1a6608b30b598216c2e360ddb200b6bac62e920b130b7287c5c111e0a8f040f8327c153e0bc904c9984ac19cab2b10b7e8247d78621f2d0f568f8143eedb2b1848fa0ac43e5a1ead10d48e4e43eed82b1de18893141a360b1b069985ccc10360beb0530984447021b4b18ba4ae2c42dd21ee904f4b5cc48422621104946e2c62e921f9d0bceb34c419da1f6d04769d2846ad60a1d6b98a02c4152e0b370494602c62e92cf310494838442ece08570f2ba9cc39e630ab10fb3826dc3f6ea730eb98c5d241bce16d7049469cc6100217490530973ed166209290b5887ac414921fad05ab62cc61002174905408244416220e010b8090844832e1ff5062c8243410f216cd0f6a825239a639631591885d243e92e5310664a64c3ca630b1304f687c4c2e921f49070e8272532634e7b05d6b84c411520897049b8387c3d3e4e910b67784c731a2f6317f188355ceaadfe31f7188279c2c9e4e9104077b8c79c62ae31c65087f3b9c63b6316b18bd8c6bfde1ed6db18e8a8417cdd6319f9fb9c832c6308010ba485bb415da2ebf1ab587b0c143a0a8d5918824a43e021ff505308243364630e110bb385b9c2e2e0a97042b8795cecf60de6de18c20042e92af9106d282f542faa0cd50f6abc74415020e11048882c4418520a290bb385b9c2e2e0a97042b8795c1c0217010564837250061d03185328219411ce0a17060c9e1bb00630a614fe8b3f444622efd0cfe8f1a45dfa317e75ae8b03839fa39dd1042d8316c14b6165b069985ccc11660cb30fb987cac1b560e1b0b8687e742dea16cd5ee88239c84221fad060c8379c2f4a0865048b8d494142dbdd18fd283424b90d9dd185898370c1386d9d16e688e7fd95a1b5d1853285e9410ca08e7048b8285cef42086d060c94abbb3a30b13556885d4c3f3a0a1b19b0bc203e3a308010ba4ab344156216b10f5887f2410521f67046b858dc166e09b70fdb82404139286d105abb9b4414c2f2d0f368c296c11661ef332b761b47d5a217a50432820dcd85e17d6f568e2b442dadaad1b3cf9717b95a317530fce62b4610da3e04f968c217416260dc304e18cefddc82dcd1052e9dc5472329140ee68c2174b22afb8126806b34610ba8a516c688c884a6560a1b070d822cc19660dab0b2d8270c18fa69c6ec68c2985d1a198d1c5b082bdbd1a3d7516868a5e04ea0e1f9d482885e73a1a31749042e82c4c2d920bc905498264db6a20dc304e1b8d45daa26f59069987aac1036) (ReplayFast.packedGroup 6 0xbe710400703a610026b773f5185a2c3d16098b06c5834cc2e6608b30659824cc2f1616cb0b6d8292c125609f33b279fa3dd2e20c09041a8312412e209450bc085b641a49d369f3d887d2326d30a4531b08591346d316e7046b8263dead240d70407775a6171e0c03395b7b5a63e0a0885064282a15cad1f56985c785d3418229f28cab4d711d3e51e5698530ac8a34ad30b5f48c4715a61a3e9ba90ba6bfd2372d39069055caa5c332d30bed2bc97a5a63c8adb7120e787abc3dde175506a187d8cec8de169e9948365c132e08b77a447f9a6156ee00922b7779a61b3e174d47447b9a619520bed2459739a62e928071045985fcc2c96092b052d8276c3fb69a717f788215418aafaf1049487bb415060cd33395a9dc5ab620d1b06cc834cc12b616a2c134c2b8cee65fc698430b3ec378d30c5d05a1826d42e6a3e717ff8829ec3cf60d7b0b1d82cec19760d8706538269c3cce1e870b338284c16fa0d03055e822f4e3726f1d0fb18591320d30e153b6bbb1c418aafaf10541a9dc410b60c5b052d834cc2e6608b3049985e2c16960a4b06658262d44e1c7a98ba6a7d230f530ae70447a442377530ce50572879db375308f7068fa2ea4150a7046c5d4c29849d567046d9d4c3625b3520a8541d48287cecae0d1ec1d4e7ca4133e8009230b893443e5a16fd044d85acc15662e49474485c4d0b520a5306ab96f830b530cb706cb82d7c9d51d9a9c754b86a4176a16970b9b8263c143e179f052fb5aa43d9de1a9868fa5aa43e5a0dcf067282e3c1b3e64b90b7e87ce58d524616c754e7ca43d5a0a1f535475aa7d692d4a8cb54feaa50912d488d354e1225b911c6a98442832157991faa984cb85d25095216390542a3a25a952aca904e482d5c14ca69ef057987bcc1a6608b306f58346c14360a5b12689255b59538009067385fdc2eae0df77a84752a62d2e0d370b9b85e7c14beb308c254ea2a4176a16970b9b85e7c14be6996d454e22a4116e8488c454e3a256151f0a98b6bbac2361530d97045bb3c23215309e90fea8239c15ee0a770fbb827dc2ceeab48cf94f24a54a52db296394aa4a43cee1ecf0ffb85b5c1bce0acf644471ca6143216e705478263dac51db298542b4ca4143216e7046b82a3c131e80090b3b74ca77a520bb50b4b85cdc103e179f052fb0c237a530801042ebcc2412320d19057387b9c3eae0cd7044787a3dca530c4f6fa4694a63d5a08e705ab833dc2ceea9290f3b82a14d31da9298b1cb44a39253084f05cf9ea457e9209f6e894c7e15745281290f1b87c7d5f6181298400a38a42d021e814dd882214190a0a614c14638a72212d62905daaa8a3ac53bc314dd8827f42ffa0bd5424496a8416adba298f568339c2fee0af75b846a8a62d2e17370bcf8297caa49b229de6485d35e8529829050c85b9c11ae0a8f04c78293c1a9e080f4244830443d5a1676fa14c5b942e2e163706478287c113e169f0b67a122418221ead047b660a72b920de10ff083045cf9290290b2f8377d57919029f7e482ed4152e0b370f478307c3f3e0af70f56b0223df93abc906368215c136e0c4f0f8f85e7d07920df6f3e4c38443ece1ee70f8b85a5c18ae0957067387ab50911abc9eee4bf72415621767066b878dc2e6e0db7043b85d5d07931ead5f847f7261802ca0906a07772617861e570fdb8253c153e0a5f04ef85fdc3d5adf08cae4c5c4c139e1ecf0ffb830bc2dae0de70be787d3c2e9e0be7041787b5c3f9e0acf418487cb43d5a1e770572830647e7e77a139f6828ec3c760d3b0b1d824ec16761e4704d38799c3e0e1e7b06338af85159208e305098368c3ca6175514cba7ec315931f49062e820f441f217a3045e826542da60db50bf68a3837993175f06e7830041b3e0de10ff0832dc171e099706af8347c1b2e1f5f048f82d7c116e0b2f06c78350414760d3b0b1d82cec2d761e7b1f38a83252f62cf08d064c2d3461d22c7b04af7fd26ecaefbb0dfa4c7ab57861df4984a7b58233e9308ad79847bd263e9208cf05d28333c15c60c893e7292b0dce930ca90b78973cb8e9308ad2755a6ec3f693eb494da4aad2566119b498ba68267bd693499704cf6ad2610020ae90b7487ba413d20de90b6a837542faaed49069b82c0419020cf705308a703da931f490b89ae6242c72de49412487f94182a163713d8837cc2fe6080b5bf8834cc116616b304978216c2e360ddb0bc289344d25e3b69298385c7c108616af0518990cbbc931f490b89879b416da09b713d8837cc2fe6080b5bf8834cc116616b30f978216c2e360ddb0bc289344d25e0dc329838337c16060daf046687d44189a256729b060927a8920d570fdb831dc2fee27b10bf9822cc2e3624d134979b3eba893984913d8837cc2fe60d33045985a2c10b6171b2ebd6612610021749055885ac413621f67048082d5c2dc60ae5045b9bf85e61208ad0f9685a74f0de17d7053085f84ef427023051d878ec1a7608bb04eb858ec12760b3b065d9cfb42f760b7b04d38799c184e0c6749c4a6844156d93898589bd62410b60c5b2071834cc2e661fab0b6d82ecc3e1a1f9306289dcbbeb130dc3148c8320d0b120d33068d85b6c802d858984658256d8e21b989ccc4988442dad998993d885fcc1166171b58c4af2842d9db189d718b8624d3419189b2928373bc3139bb1126287cb4d25eee89067385d5c2feee720f744dd11c18220be7367d63a26176a0b375544827a42faa27b106f985fcc1a6608b30b458216c2e365d7b4c686aa27e5120d9f4544c2984b835f289c5b082bdc8c2e4e7b06cf78a2737620be706178273c3dae1fcf7a8477227991216cf053093aac1a3dcc898b1ca6ec41a3df489865b8367d1e11d4898530a9224feae080ed244c58e537620b8ec244c2a155112080f05c78304591121676d444e1c251111c889a73daf0c311130a614b84b02257e120ce73b9db1c241b2dc089857b8367c88d6bc30df84fac25be13f7093b9d8230d7862cf09865ba3c263ebe8b08fb84c5fdd6e13175706fb954932e1308f73b9d8347d8e13))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x93b059d85b1c124e1fa7056382e9c57c26785041e87bd4117a0a4cc6dcc31742e260a7b0b3d879ec1af6163b049d82cec197609a70f3387b1c164e166715f09025cf9ca1eef6074bd9c43cde30e9043199e141426083d0bb1822f43ca61695378e73ae618021f49419c82aa4162afcb90b5d858ec14f60cfb06fd8201c2e0e0ca9457485ae418620d1d0f77b03a5ece21eaf05aa99f5cdaee086143d87f2e61802f8b9041abfbc414560e2b0f57834cc2e666eab050582a4417821fa9390e838855361f8b9860087d241b2adb39065882f04e43a0da105d0b9ce43d5eaf390654834750f620afb0b7d824ec3e760c070643a5ce35e73167b04bd824ec3e761f070703a5ce62d726c58f39ce41a5ece21e6f0f778218c15c64e0aed9cc7d2461d20c314834bd9c418aa0ca90f3787bbdf5e27ce504318254d89e1833984008ca041be617f30699822cc2d161f330b9c82ce413320d990bc082764503da5398fa487ad42f0a0d85059787abd81e2f6710f3787bbc10c60ae305098269c2c760a7b067da2ba5dcd181398ba4a01c4116617b30bf98382c1096164b06a585f2c1856092b0f7585fac14360a5b04eda0765ebb209290554b48e42f0a0d85059787abd72d2ce68e91cc30043e92bbd90597ae5a4162a1e6f6734820d410c61eaf187482ae41b2a8039375585aec1b7671573b99a09a42c761f3b0bf1829ec19f60dfb040385c1c3f4e0b4706da832a42d72169533ebbf1a4daed803984008300416260a9105e0859e410f2721d0541826641c421f930bc0820cc12660d9d069982bcccc11bbd98600826e43ea2b3d9163da136413421fc1390e6cf662e2616bb06dd9907c2c761f3b0429858cc14f61fa705b39cf5c168ee96977d8836d3ebb3174905348232571d21e490579827cc1a660cb304998346c1b1637d9059c85a6549d21eaf055c83615b9d20b2f0fa8b2b65419181d98ba4ba3c4e06e1739059c85a6551d20b2f065ca83a42f0a1f514e6c829a595b2a0c9163da93a415a20933184c834cdb1d2d270e56cc5aec3d760dbb3b518a7842c76093b0f9d825e4100e1fa7068382d1cd9dd9cd98ba4824a4eea20aa9067692cdda4e21fa93ed4828542d860b03067c613668deea0c92b9bb6dc5df6198d985e18595ccd2e6656e46cc362418320ae5606c8595d21b36657706cc5d7c18067610e06cc20042e92ad590b4087a0418520a290f2b82b241b9209970ba6bb564dfc2d329053085f84ef421f2d051d878ec1a7608bb0b1d824ec16760cbb3c3785eec16f609a70f338309c18ce1727050ba6844e04617e6f6aceeec54c31ad59dccc85d2520b21639702cb6564146e081f0b6482f24123e6fe10ba69a4abb2b3085d48ac834dc16ba099f0ba68300c14c23fe313716456614c217e104f09de8414760d3b0b1d82cec2d760b7b0f7d8241c194e09a70f3d8281d68b275732e7da69642e9a4eab7d74901bc13ad9a59845bae16504b2083506cab896560b20aa9492cdf85cea2de2598534821545f226a56c12ce516560b20a693ad1ab16462ea71b2d62cc79bc1c2a0b2f0bc29e6ab68b31f2d5f0cb85a328b31f49055482c5419520b2f0618a1ba370b30a2b0495834cc11660933068d8262c49a2c9e8d82cc5d251fd20928c82ce8165c0b3bc0943d4681674d228f990f96b7e63ff33a5e90ba6aeec3bf330c1134d087b3c2dae174d758463e6614c20c1134d082784ef421ecf0b6b830bc2e9a0a3b0f1d834ec2e7679872e7d8cec49bcec7490b1d824ec16761f3b04dc85aec2f760afb05fd87c1c188e0a0704c39e1bd26d216b90467b4ba41c2a1f4f041aadec41b2a725506676e6662e920b130536859b43d6e084f05cf8357c2e9a0b9d1103bea63c3330b13057485ba43dd209e90b6a83755a13217930fcb87adc109e0b9f0f6f8277c13ee0ae506af85d357532fa99860885f3b7533085d0b1c9bf85e6121f2d3c37829842fc209e13bd0835bc14761e3b069d822ec2c76093b059d832ec2d7617bb05bd8269c3cce0afb05fd87c1c184e0a07063385c9d342216b90b97b4ba43d32ec7104d785ce4131608b32117742662e920b135c8c82f94111e081f064f82a7c3eee085d05729ba44123e0acf0ba69bf85e6121f2d3c37821bc14c217e104f09de8414761e3b069d822ec2c76093b059d832ec2d7617bb05bd8269c3cce0afb05fd87c1c184e0a07063385c9d342216b90f17b4ba43d320aaf1cb085ce47722088311b085a2b7233085d770c87cb5fc321f5d046e8595c2f6e36810bf9822cc3e66175f0ba69f2acec21fe198fd6b78637c33174d3710778672152174d3c907b8678832f619485485d342dedf6198572ae8654c328be90b7ea1fa34c331e5706f39a09443f2abe8dd0cc20042e921639520c85a043d02091105888795c132e174d3c378285d701217e70bf082784ef420a3b069d858ec167616bb05bd87bec120e1e7b0503beba348336fe145f47106610ba0b130fae82374178616570bdb835742d260bf71b4082fcc2fe61733045985e6c3e660ae50baf85d34ec226fe110638d634f0de176ec7f4c37cc2fe66fe10699822cc2d161f330b8db27a30fd36fe15dd4aafa48822ab490ba6a97a357d31e571f9f8239b17d3080171f4826055692174d045b78fa62e92085d0494837cc2fe60d33045985a2c3e66171b5af483375ebd39b4955a46d7a78bd2441155a485d34d341a5e98fafa46238bd30801042ea67a412320d19049c667a75692174d0b7bb27a614c209e13bd082ce42e720a3b0faca93a42c761eaf187485aec1b0a53613f6d9baac16aa2f90c774c2a5c3d1e0c1f0fcf8597d8dd21fd56f3471ba7dad2de68c374c5e1458f5fae98fa485e143ea22c7b3cd5830c532d20ca8c574c347418621e8928a674ba6dd560d8505188be441a3a0b5543d887a24d2eddce98ba4824a571d21e490579827cc1a660cb306c5ba3a42e2a91f0d274c200410ba0cd9056cb21c371d376b70ba4763a615e609690f247a3a6589274b6d474c217503e20d9942f882b74106a0a7d0bdc85b0b41d3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa61706c9b1ac2c7261570baf764978c4aafc5709283534169a174d0fa6832dc16be8d0504af784972152c0f977128357c132e091f045bacea5cbf1ee2584008217417020919068c82b9c3eae0cd704478213dca51c62586c4b089415621767066b878dc2e6e0db757e2ac8942e9a0cb6d912ead2414c20c11065b9706c3dadc2258b8985b8c15cad82505298795c3f6e094f054f8297c13beafc50498b1094169af6450b6f710975692b8250608830bb704b8a890faf7609612620c195fe2831b410ae09b7062787c7c2f3eafc52c23a00942e9a0b5ec012ead2515120b5edfe2e9f154ad2174d67e2abf163faaed68e7e2d104418220de7056785f3d5692f6455d4269f1610ba16390542ad9142dd21ee90b6a837542faa6fe171e283374192e081f05cfbd7a3c78b0801042eb2d151b8a0919068c82b9c3eae088f049c8acbc4f618dc5840085d2418ba9cc5048882c44185209970ba6abe443e5a3f3f3c378285d701217e70bc2829842fc277a139f6828ec3c760d3b045d858ec12760b3b065d85eec16f61e47065387a9c134e1e67057d8309c3cf60c674d088af84172eae45048bb8b1460ea08174564b4da42dba16f10f4a9d85bc58b168b04c5834cc11660d1b0b6d8296c802d9cc5ea6283534169a174d048f8257dfc32ee18ea62c5d241626ed4906f282f94146e0a93048fabe458f521f2d1f9f9e1bc10debf454c3887a645962396106708220c2e723eb775a26fd16163ed71175a285ccc3d160a613bd082ce4fd460a3b0fac823bc2c760ae33e729e4ac194e09a7049aab913d68b0d5b04518b333968b085d058985e4c3f2e1eb704278357c2e9aaf910f968fcfcf0de0d6f05309de8414760d3b045d858ec16760cbb0f238329c134e1e670f3d8319c2e4e2be15722837bdec8a7ea3046f85a2d0522d711069985cbc2f160d1b0bc2832e415ba0dbd1dc8a2b24135dae458fa49915c1912e748fb22c23351a09b645ed2287e5c109e0b9f06afae6642e9a0cd50f6aa7e43b48be0594e2285e9410cae24504cf829bc15de174d30e7b4ca3c48bc2455702a3fe3848b0997048b8285c2e9a61cf79846711610021749062e85c4dfb0a1e8104888344416221711061482b241b92099768fc9bf842e9af309053085f84ef421f2d051d878ec1a7608bb1f9f9e1bc2c76093b059d832ec142e17bb05bd8241c3c8e09a70f338309c3cf60a07063385c9cb75e2be10bf3a6844172e772f262c87b4c3ca60da304ca8284c16fa083d4564822f4157a5468fec2e9614123e099f045b9de856b0a0d4d05a6b036412bdb585fa849845c3e5a16fd10d46961610ba174d0601b4ca43e5aa985069b82d744bdda985c4c2828dcd2558985840085d2414c217e13bd093aac14761e3b069d822ec2d6209b12037858ec12760b3b065dbf9a413ae17bb05bd8269c3cce0c27063385c9d3421ba858ba4a95a42e9aab05060885b5c3fee0de7056785f3c179e1ecf7144829842fc209e13bd087cb414761e3b069d85cecb9f6163b049d82cec3e76e1b13c3785eec16f61ea70623879ec130e08cf49b4b1c15810a083506caa4964e4aa0aa948d88333b810b17490fa483174142a0915070a824a42e9e0a690bc28eb54195208690bf69d85c2dba20f8e382c28ac1a560d3306598346c2db6165b200b6ac162e9af30506088379be60bfa99702ca9a45860a0d377da487b3b860b6525785487cb4ef423f3f051d878ec1a769bf90b9d63416191a89f906d285f5419aa1ed5408287e5c3d6e084f05cf87b7c13be0d5f0ba68c88498e2081b78e8834cc3e5a093332d5969442f9d8105d3028207c193e0a9f5702b03e4123dae0586c4830654d22091f043285d357a52c20504376981610ba8205066e8325c1a6e0c5f052fbed243d9e0a650432833dc14de0c1904cf85d358612c2058f969e1bb040b08014a0285a042cae1e57437c83624132e174d76acb85a43e5ad030ca02e9015c0b29ff8d202c2f0df00a0d89486c7e01617ee0a650fd283194105e17ef0bb787e14fdc20a3b069d858ec16760b7b0f3d8f9c410c64ea50ba8a65a33ff38ff906c48299581f2a5e8c7fce0fe5cbf20c197fcc9de8418220a3b0f1d834ec2e760c2f1f9fa6fe62c76093b059d87cecf0deef490bdd8269c188e0c6704c385c24b5f583f98b1c85e9410ca0a6172fc830652bf2e1690ba687bbc3cde1f5f28e7657e63e5aa5f8f2fcf03e42deda5f9bbd0828ec2c760ca704d39d5cd53f2486f27556a7e63dde61cf0f37627e7c33216e3646cb07e3a3f3178506c285f9d2fe20816e0fcf23e4136a1735065a8f9c414f61e7b06bd858ec16760cbb04d38799c164e16677d7c8595d0df3c0f904cb7ebe610bab2f90ba6b03e48c2a1f5d0bdb82fdcda4a6156d97cc31742e260d5f0b7b85d7c123e0d8f045b8267c3ebe419b0b1c829848d2e0bad547c879bd81d21eef4c7c8794c1b460d1305099d9a416fa083ccc7cc7d8cad8a7a56d47cc218d78d1c8f9cc6cb03e41abe16f704cb8247c1b1e08b7407c703e62e9a9f28c07cc5d256752174d04cf87d7c8336163952bc87d9416ca4b8f0f3787bbc3ffa24d1068d82c6c2e361f1b044dba3c5d0120d330b99822cc196616b306d982bcc1816168b0465828ac12b61ecb0bf987d2c15662e492c14824a42ce27769048a99824a7724a1cd2bcc2984175a5cfb409c82ab43d3aa5394fdc87d453cf21eaf6ddca83241bda16bb320f858ec2c661763048e8350c2eaa3ceecf3cc31742e260af9663c92cdd94f216bb38ab9907c2c7608530b1985d8c123a092739eb9dccc79de17a31530729e618021f49163d91bdc13420c31390e832a43f82267106bc82e0c142a2bd9252b9f3943dddcc79860087d241a520bed0f4abc1e458f609a1390e85f043f820c6905bd823ec2c761f3b040382c1c820df0798600831743d767157656c824ec3f820abd0bbd827ecaf261758cfdcc7d24165eceb90534a36e41952175105f6b6ee520d2f6710f3787bbc10c60ae3315976ee618ba1eaf18749baac2d761ebb04dd9c55c2c76) (ReplayFast.packedGroup 3 0x15f8aeaa50b7285c5c2c6e0c8f050f8227c2d3ec569755285b942e2e0c8f0b478387c113e169f55a485d341a3deaa5fe52828642dce09e70b278353d5f8aa36904f4859dc1822dd6904077f2961802f8a50520838443ece1ee70f8b85a5c18ae095757e2829841b2e174d55a493aad2ad1f8a5c774821741626d9250fae8237417861fc304118364c172616570bdb821dc1bbeafc50498bd49415d216e904f485b542faa27b105fb837cc17e617f3069985ccc116608f30f6587ccc14c2e0d93b0883044ef42175f051d834ec74f2174d2e95858ec16761f2d06538269c3cf60c671c928af847e7eae450bf77d497ec8a0adf05a6918542dfa))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 68 ||| neg 72 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 68 ||| neg 72 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 68 ||| neg 72 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| neg 124)) (b32 : f 32 = true) (b39 : f 39 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b68 : f 68 = true) (b72 : f 72 = true) (b96 : f 96 = true) (b100 : f 100 = false) (b103 : f 103 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b117 : f 117 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 78, 86, 97, 106, 113, 128, 137, 145, 193, 200, 207, 213, 215, 234, 249] := by
    by_contra hno
    have : (neg 32 ||| pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 68 ||| neg 72 ||| neg 96 ||| pos 100 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 78 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 137 ||| 2 ^ 145 ||| 2 ^ 193 ||| 2 ^ 200 ||| 2 ^ 207 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 234 ||| 2 ^ 249).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h137 : (2 ^ 137 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h234 : (2 ^ 234 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h78, h86, h97, h106, h113, h128, h137, h145, h193, h200, h207, h213, h215, h234, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 234/2=117 by decide, show 234%2=0 by decide] at ek; simp [b117] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

end Packed34Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L1Proof : Packed34Bank.R3.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed34Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L1Data.link m sz extraU0 extraU1)
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b117 : CertH5.Sinz.extAssign p w 117 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (117 : Nat) = CertH5.slot 52 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, false, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed34Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b32 b39 b43 b48 b53 b56 b64 b68 b72 b96 b100 b103 b106 b107 b117 b124


namespace Packed34Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3fe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 96 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 96) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 96)) (b96 : f 96 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [192] := by
    by_contra hno
    have : (pos 96).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 192).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 192/2=96 by decide, show 192%2=0 by decide] at ek; simp [b96] at ek

end Packed34Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L2Proof : Packed34Bank.R2.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed34Bank.L2Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L2Data.link m sz extraU0 extraU1)
  have b96 : CertH5.Sinz.extAssign p w 96 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, false, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b96


namespace Packed34Bank.L3Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x7fe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 32 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 32) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 32)) (b32 : f 32 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [64] := by
    by_contra hno
    have : (pos 32).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 64).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 64/2=32 by decide, show 64%2=0 by decide] at ek; simp [b32] at ek

end Packed34Bank.L3Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L3Proof : Packed34Bank.R1.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed34Bank.L3Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L3Data.link m sz extraU0 extraU1)
  have b32 : CertH5.Sinz.extAssign p w 32 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, true, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L3Data.block (CertH5.Sinz.extAssign p w) result b32


namespace Packed34Bank.L4Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xffe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 56 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 56) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 56)) (b56 : f 56 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [112] := by
    by_contra hno
    have : (pos 56).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 112).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 112/2=56 by decide, show 112%2=0 by decide] at ek; simp [b56] at ek

end Packed34Bank.L4Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L4Proof : Packed34Bank.R0.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := Packed34Bank.L4Data.last (CertH5.Sinz.extAssign p w) (Packed34Bank.L4Data.link m sz extraU0 extraU1)
  have b56 : CertH5.Sinz.extAssign p w 56 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (55, true, false) (by decide)).mp ⟨i, (coord (q i) 55 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L4Data.block (CertH5.Sinz.extAssign p w) result b56


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 :=
  (Packed34Bank.R0.main (Packed34Bank.R1.main (Packed34Bank.R2.main (Packed34Bank.R3.main Packed34Bank.L0Proof Packed34Bank.L1Proof) Packed34Bank.L2Proof) Packed34Bank.L3Proof) Packed34Bank.L4Proof)

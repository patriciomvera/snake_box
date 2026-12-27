import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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

namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9866092675))) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 37935634358277))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 117877573070759544562450567))) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 40133852209157)))))) (.fork (.fork (.fork (.fork (leaf 40134925950981) (leaf 40134926082057)) (.fork (leaf 79790579942186610048679940) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 1155085) (leaf 24740957888517)) (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837)))) (.fork (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 86321394720901))) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 43432789794823)))) (.fork (.fork (leaf 43433863536647) (leaf 43433863667727)) (.fork (leaf 81604190059559036492267526) (.fork (leaf 87420906365063) (leaf 96216999387271))))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 120295719893927177397289094)) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)))) (.fork (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))))) (.fork (.fork (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 83418980732527781374738436))))) (.fork (.fork (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 1237015))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (leaf 47832447049751)) (.fork (leaf 84022336846697872777953286) (.fork (leaf 84023517546408279848181778) (leaf 84023517546404981246148614))))) (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 100615582834823) (leaf 122713866609000723063652486)))) (.fork (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 13745439023113))) (.fork (leaf 31337759301641) (.fork (leaf 48932092846101) (leaf 84628054144109948558278664)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))))) (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219)))) (.fork (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 3959644179))) (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)) (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 10671579275)))) (.fork (.fork (leaf 12550660251) (leaf 14698143899)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))) (.fork (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 121506840682651)))))) (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 52228882915343) (leaf 52231030431771))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 105014032031887) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (leaf 53330676293657) (.fork (leaf 106113677910169) (leaf 106113677910161))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106113677893785) (leaf 106113677893777)) (.fork (leaf 106113677861009) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)))))) (.fork (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 125906229502117) (.fork (leaf 125906229436549) (leaf 126945623549545180858433668))))) (.fork (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 56628003266567))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (leaf 1384489)) (.fork (leaf 22542605918217) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))))) (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760)))) (.fork (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056))) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))))) (.fork (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 130304812884109))))) (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (.fork (leaf 61026184060943) (leaf 34637770743847))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122137102))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957943849737030778894) (leaf 96218744414351)) (.fork (leaf 105015105904783) (.fork (leaf 131403384971407) (leaf 131403384938639)))) (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 35737416622125))))) (.fork (.fork (.fork (leaf 35737416622121) (leaf 35737416605737)) (.fork (leaf 91882494582086001678942224) (.fork (leaf 106114751783081) (leaf 132504104607917)))) (.fork (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132504104607889))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))))) (.fork (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 64324987412517) (.fork (leaf 64325255864341) (leaf 64325524299813)))) (.fork (.fork (leaf 64325524299797) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 134702859460787)) (.fork (leaf 134702859460773) (.fork (leaf 134702859460757) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65424767508519)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34638307680295) (leaf 65424633258023)) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)) (.fork (leaf 135802505322675) (.fork (leaf 135801968418967) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 35737953558569)))) (.fork (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185))) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865)))))) (.fork (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))))) (.fork (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (leaf 64) (.fork (leaf 192) (leaf 4362592317)))))) (.fork (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))))) (.fork (.fork (.fork (leaf 8657575993) (leaf 4362477601)) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 12953575585))) (.fork (leaf 17248559295) (.fork (leaf 12953559201) (leaf 17248559293)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124808194449539))))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55530236715013)))) (.fork (.fork (leaf 97926681115943859833552900) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 136617030250594996665729156)))))) (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56629748359175) (leaf 56630687948871)) (.fork (leaf 127007083520135) (.fork (leaf 1646665) (leaf 57729259987013))))) (.fork (.fork (.fork (leaf 57729259986953) (leaf 57730333745221)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138430640403999518663131274) (leaf 1679437)) (.fork (leaf 51132458688581) (.fork (leaf 59928551710789) (leaf 42336231399437)))) (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 59929625468997) (.fork (leaf 51132458639373) (leaf 59929625468941))))) (.fork (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 52232104534087)))))) (.fork (.fork (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 61029271330891) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))) (.fork (leaf 100949364644899552838074382) (.fork (leaf 1712209) (leaf 53331750412365))))) (.fork (.fork (.fork (leaf 53331750412361) (leaf 53331750395977)) (.fork (leaf 132505178579089) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506)))) (.fork (.fork (leaf 121510599237829) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65426915254295) (leaf 65427317907527)) (.fork (leaf 52232641372183) (.fork (leaf 65427317907479) (leaf 65426780905495)))) (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))))) (.fork (.fork (.fork (leaf 1777753) (leaf 53332287348809)) (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 66526963769417)))) (.fork (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 136903762026649))) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))))) (.fork (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 138003542139035) (.fork (leaf 138003407855771) (leaf 138003407790235)))) (.fork (.fork (leaf 1810525) (leaf 68725987057741)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 105181121517887267174711324))))) (.fork (.fork (.fork (leaf 139103053717709) (leaf 139103053717661)) (.fork (leaf 143871470702081848601313436) (.fork (leaf 53332690001999) (leaf 69825498701911)))) (.fork (.fork (leaf 53332690001951) (.fork (leaf 69825498701903) (leaf 53332689936415))) (.fork (leaf 69825498701855) (.fork (leaf 144474900589715786290544798) (leaf 1843297))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332690051161) (leaf 70925010329693)) (.fork (leaf 70925010280529) (.fork (leaf 53332287299617) (leaf 106390194929471084095537232)))) (.fork (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))))) (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))))) (.fork (.fork (.fork (.fork (leaf 7718396003) (leaf 7181459523)) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789635))))) (.fork (.fork (.fork (leaf 15772475619) (leaf 15504007331)) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133)))) (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 64328208785445))))) (.fork (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311)))))) (.fork (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805726941411) (leaf 131407143526599))))) (.fork (.fork (.fork (leaf 131407143526567) (leaf 135805190037671)) (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985)))) (.fork (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807751488355205487820840))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 136905372803301)))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899561) (.fork (leaf 136905372803241) (leaf 147498100627510491568734376))))) (.fork (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))) (.fork (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 1941613))) (.fork (leaf 68726792429645) (.fork (leaf 68726792429613) (leaf 59930162339885)))))) (.fork (.fork (.fork (.fork (leaf 68726792233005) (leaf 110016824881924623630630988)) (.fork (leaf 110016824881924623630630956) (.fork (leaf 139104396091621) (leaf 132507057823949)))) (.fork (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565))) (.fork (leaf 132507057627309) (.fork (leaf 148707174039094307952623788) (leaf 1957999))))) (.fork (.fork (.fork (leaf 61029808201775) (leaf 69826438094895)) (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058031)))) (.fork (.fork (leaf 140203907735727) (.fork (leaf 149311710744885116767158446) (leaf 141303419363561))) (.fork (leaf 141303419347177) (.fork (leaf 141303419314385) (leaf 149916247450678124873580720))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124873384112)) (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))))) (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 68727329300533) (leaf 112434676557187077582389332))) (.fork (leaf 112434528969722038816768052) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))))) (.fork (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))))) (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975031351)))) (.fork (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942))) (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440055)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393833)))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775456473))))) (.fork (.fork (.fork (leaf 136905641238745) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8389615707)))))) (.fork (.fork (.fork (.fork (leaf 8389615675) (leaf 8523833451)) (.fork (leaf 8523833435) (.fork (leaf 8523833403) (leaf 8255332459)))) (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))))) (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599027)) (.fork (leaf 17114816747) (.fork (leaf 17114816731) (leaf 17114816699)))) (.fork (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732019293)))) (.fork (.fork (leaf 68727732019261) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245757))))) (.fork (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)))))) (.fork (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 2105473) (leaf 70927023611969)))) (.fork (.fork (leaf 70926889394241) (leaf 70926620958785)) (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 141303956250817)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 4210951)) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4243725)))) (.fork (.fork (leaf 4292877) (leaf 4210959)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4276501))))) (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4276503) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))))) (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893)))) (.fork (.fork (leaf 4325661) (leaf 4342045)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4325663))))) (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4309293)))) (.fork (.fork (leaf 4358445) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292913) (leaf 4309297))))) (.fork (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4276535) (.fork (leaf 4358455) (leaf 4227393)))))) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4276549) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941)))) (.fork (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4292943) (leaf 4309327))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 4243795)) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (leaf 4276567)) (.fork (leaf 4342103) (.fork (leaf 4227421) (leaf 4243805))))) (.fork (.fork (.fork (leaf 4292957) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729)))) (.fork (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))))) (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 4227433)) (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4292973) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4227445) (leaf 4243829))))) (.fork (.fork (.fork (leaf 4276597) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4276599) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4292989) (leaf 4325757)) (.fork (leaf 4358525) (.fork (leaf 4211071) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4473223) (.fork (leaf 4440461) (leaf 4407695)))))) (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089))))) (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4538779))) (.fork (leaf 4424093) (.fork (leaf 4407711) (leaf 4424101))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440485) (leaf 4506021)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (leaf 4407723)) (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4424109))))) (.fork (.fork (.fork (leaf 4440493) (leaf 4407727)) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4555189) (.fork (leaf 4407735) (leaf 4456887)))))) (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4440509)) (.fork (leaf 4407743) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4440517))) (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4489675))))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (.fork (leaf 4522453) (leaf 4538837))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4424165) (leaf 4440549)) (.fork (leaf 4424169) (.fork (leaf 4440557) (leaf 4407791))))) (.fork (.fork (.fork (leaf 4456943) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))) (.fork (.fork (leaf 4555249) (.fork (leaf 4407799) (leaf 4424185))) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))))) (.fork (.fork (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))))) (.fork (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067))) (.fork (leaf 11677319179) (.fork (leaf 12080734260) (leaf 12214951990))))))) (.fork (.fork (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13690830859) (leaf 13691347020))))) (.fork (.fork (.fork (leaf 14362001419) (leaf 14362435670)) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875)))))) (.fork (.fork (.fork (.fork (leaf 16107266160) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))))) (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))) (.fork (.fork (leaf 11543085075) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14362001427))))) (.fork (.fork (.fork (leaf 14362501206) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))) (.fork (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696)))))) (.fork (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536))))) (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (.fork (leaf 112160387203096) (leaf 117657945423896))) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 10201423896))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15771828248) (leaf 131951596797976)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))) (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))))) (.fork (.fork (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 745507)))) (.fork (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))))) (.fork (.fork (.fork (leaf 1925283) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 95668786282536))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98967321215016) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 112161460944936) (leaf 117659019165736)) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275165736))))) (.fork (.fork (.fork (leaf 15771959336) (leaf 131952670539816)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456)))) (.fork (.fork (leaf 95669054717996) (.fork (leaf 11543207980) (leaf 12550766636))) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 112161729380396)))))) (.fork (.fork (.fork (.fork (leaf 117659287601196) (leaf 11543470124)) (.fork (leaf 14698250284) (.fork (leaf 11543601196) (leaf 11543666732)))) (.fork (.fork (leaf 136350985551916) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 112161863598126))))) (.fork (.fork (.fork (leaf 117659421818926) (leaf 14698266670)) (.fork (leaf 11677818926) (.fork (leaf 136351119769646) (leaf 100067638165556)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (leaf 13087703092) (.fork (leaf 112162266251316) (leaf 117659824472116))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196)))) (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566))))) (.fork (.fork (.fork (leaf 12214362166) (leaf 112162400469046)) (.fork (leaf 117659958689846) (.fork (leaf 12214558774) (leaf 14698332214)))) (.fork (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950))) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499)))))) (.fork (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14362001467)))) (.fork (.fork (leaf 14362828886) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 876603) (leaf 1925179))))) (.fork (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139)))) (.fork (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13690830915)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691805772) (leaf 14362001475)) (.fork (leaf 14362894422) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))))) (.fork (.fork (.fork (leaf 1925315) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))) (.fork (leaf 16644595832) (.fork (leaf 117661435084876) (leaf 13690953804)))))) (.fork (.fork (.fork (.fork (leaf 14698512460) (leaf 13691084876)) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 136353133035596) (leaf 14362042454)) (.fork (leaf 14698594390) (.fork (leaf 14362173526) (leaf 15772336214))))) (.fork (.fork (.fork (leaf 131955757547606) (leaf 14362239062)) (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 876635)))) (.fork (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339))) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990747) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440)))) (.fork (.fork (leaf 16107044971) (leaf 16108052592)) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419))))) (.fork (.fork (.fork (leaf 16644923512) (leaf 16107069552)) (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427)))) (.fork (.fork (leaf 16644989048) (.fork (leaf 37716295688) (leaf 37984780302))) (.fork (leaf 38521847846) (.fork (leaf 39058980934) (leaf 39193231434)))))) (.fork (.fork (.fork (.fork (leaf 39461732434) (leaf 39864483934)) (.fork (leaf 4964915) (.fork (leaf 5046879) (leaf 5128759)))) (.fork (.fork (leaf 5128809) (.fork (leaf 5210739) (leaf 5292669))) (.fork (leaf 5374599) (.fork (leaf 44834103871) (leaf 5554845))))) (.fork (.fork (.fork (leaf 5636775) (leaf 5718705)) (.fork (leaf 47653020231) (.fork (leaf 48458424905) (leaf 5997267)))) (.fork (.fork (leaf 49935000141) (.fork (leaf 6177513) (leaf 6259443))) (.fork (leaf 6267475) (.fork (leaf 113) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29198544832c41a8121198649858927c330cad051d8321c6031261986008201c3c0e089b0ecd87d6c1476159b05b882e645033082106a04c0662c060a0312f482e642d3a27e9846e82fb277d30c010fad828ec1ae209a112f44b7a62f4a1db916e4497a62f4a15b90ecc4a7a6145217a498f4c226c190d21e98fff85b3469d221210b9649ba6190e1687044d87a6c100e0c470bc3886a269d31fff0b66859d271d30c0905e687d8a61d3177105d287ffc2b921dc9060449da66f92172c9db4c28cc1a962e6899b4c268c3ffe1dcb0bf5859d44ad315cd0fb14e5a62da617ea94b4c7d2c2fa61dea90b4c76e42f493e698ee985aaa5cd316d5056a85f7414c13a69844d8311a54d3159505f64c9a6195a15a30f5185a8c10860a431c34cf8a4102528698ad18210c11261ff49fd4c32b43d4616a305218f4a27753349106a04aea63dca33a98b928302247530a8906a08576c6b531e9b0b4d496a63ee217a50be4820a4151121a99f948568a7d5315a3064385a1c11361e9b04038311c2f0e2d289e54c7dc4188e1e47044d8766c3eb61ddb1714482a63da20a889f94c5a8c7652372984298204a4e531e8d0fff4eca6195a1ea30b5187e0c7a53175d05f64b4a63d4639290b898204a72530cad0f5185a8c193a3e298fe182fb25c530a890f6882dc24c530b4d06044e8a613461fff0f1585fac121a2c298f6687d8a68531fc50409490a616560d05041985e2a605337c90f15480a61a1a090d0b6182cc26f9316d3065549f2613a616ca9de4c920457930c471a888bac47b93089b0fad4b72618021f7118648201c140e1e07044d87a6c3b360a5b0fad8321c2bb6159b04c8856442c060a030ede87df453423c109864c30043ffe26b11e848d4446aa231c10b018280c3b7a1f7d14d88b0843fde174f0fba8a12414b6165b0f2d8226c15361e9b0f8d85aec3b760cdb06a08d2245f1215d10b384a126132215910b088238469412f898fb885e94195a15a3052d8596c12b6089b054d8266c3db60c7b0b83855ec15120ab10564821e4142a0c930b1285df42ed209d1064e877e269131689056882dc4111a27090b69828cc1a9635b1053049c262ee20bb30ee5830241a2209749e84c30042ee21f710fff8b8c42c060a030ede87df453421e9b05cd8336c3c761ebb043d85bec5d622c210ba78a6c43fde1f75117885a842d620cb104c8822bc183e0a5b1be885b3411360b7f0b3a87b6c3afe0bcb0544855fc13a616890f3f85ecc3b7e0d11060448bc62f4a0cad06b8859c4111a2fb104c88296c12b6089b04cd87b6c2fb60a7b0f83855ec4ce229710ad2857f43eba08dd0ed04a5c62f4a15a3050a87b2419260c530409499c63ee217a506568568c15120c490b68828543f720a530afe876942eba08dd06424bec6180216110f50825d43b321dcb0b0785b4c1a9635b1856a85f743b1a1d9e94d8c32b42b461e7d0abe8eb025d630c01199887dc24d630c010fb8856fc14fe167f04bf855fc3afe0b7f15a88b8c42c060a030ede87df453421e9b066d884c466630c470f238226c3b360a5b0eed826442b2216a11408484c67fc2223104574b8c61802098718308766c2d420d5b04c8488c63efa2c2114d085d3c3d360cdb0f1d85bec6fa20d710446892426fa30c010fff87f342d420cb104d08568413220c1f0f7a876642f7e0a5b0b66821fc2c1e089b057485dec3ff60bbf041a85f342efe1fbf063f87dfc17fe08ff0eff833fc2bfe0aff04ff87bfc2dfd2b519a888d5442c060a030ede8c9426aa30c010fb88321c2d0e0987044d87a6c3b361f1b0f6d8336c1ab632109928c7dc42f4a0cad0ad187ffc3efa2c210ba7886443d360c5b0f2d825ec132215910b088324411c216c9050a8324c102616fd05f6879f479412191866d8aa427d231f71062d8796c13220cc906484aa461802169b06a089244111a34918ae882dc24923177105d28268c3ffe08f51b108352c2e9616d30ee982ecc3b9617eb0b558c38412e93511860087dc4188e16470f238226c3d361d9b052d87d6c2d361ddb1908c26442b223c1186a082f043bc21671066482a22502317110b388212415113fe18bb882e9413461fff17108352c2e9616d30ee982ecc3b961e2b0bf585aac66c216b118308580c14061dbd161087df45342174f0f4d8336c1ae2088d1730823d461c30d110b3a830242b9a1dc90fb18254c2e9a1f2c99b0c7ffc51420a030fbe899843d361e5b04c88584416ea16cd060f4b9863ffe08f504ba4998618021fff0b4d8336c1a823a210ae8859c43fa20c1f0b668343260c31f71064385a1c130e089b0f4d8766c3db60cdb06ad859c413221591042485c44151129a18fb887ffc3cb615db04c8856442c221711047082a2410223ca18ff787dd469430ab504ba8f884159528a1860087dc4190e168704c38226c3d361d9b0f8d87b6c19b60d5b06a08564417821de10b388c48615620a889090c32ac7c4316d30ee54b886744236218fff823d42da93a218fff83234183d322185d28249415d21fd89610c32b42b461efd04fe82fb42cfa08129010c2e94158a16a90bac4df06132215910f8882f841a8133c186568580c1406097d0f7e82fb24b830cad049e830f417d931c186568568c2c060a0304be875f475830bed0b7e8204a65831f710bd28796c2bb6097b0b43826442b2216030ff087d64151216c9050a49d063b361e069da0c774c3f652b418600832b42c321e19192082e641a7a0bed04038281c3c0e089b0f4d8766c3e76173b0acd8c10264830c01051d858ec11360a9b0f8d834ec1176304186a08316417c208d897c0c7dc42f4a15a3051d858ec3c76089b054d87a6c3db60cbb0623822ec3cb6097b104089204142a1ea504d282a2410261fe10ebe82a44147216d89240c5e942b46175304698204a41031f710bd28568c104a0c2504f282a241026089104fe85ce25a030c0106568306414320d4105f682f8414d2097d0548830e415b13a018600832b417321d990534859a418320a191c00c2fb450030d410f038766c2b35) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25b512fa826f42b7a09af0ffe828a42d0e36750f4d8336a4beb17a51cfac28a453eb3099133c4c7d679ea3af50b9e85c3c3c1e0d3719ba4ebd62ffe0af7054f85f7c49e93cf58bff87b9c2e7a1f96927ac5e94195a17ff19ba85cf42c7a0b3d055f8219c2dde0d3f1f3a4cdd62f4a0cad0bff8571c141e0c8f044785a3c3c7a083d1f3ac28a461320bec9b3ac7dc41ae20b710b5882ac43da22cd905444b1d618020cad0fad82b6c1136099b0f8d824ec4bd20b9913dac58643c3231b895dac7a6c140d33b58fb88568c168a1f4519824d6d67b92080692dac32b42b461f030b1b8de143d453eb58f2187a8a5d6b08010bb882e94115a09a30fff82b4c186608b305d982dcc2de60d0b0ee5856ac10d60ceb0bf585c6c7caa0aab04d58274c10661673050585b2c3ed61e1b05258fd544baa0c0904e285e2477aa1f630ae687c9419fa1f930f72875d43fb2165d065087fe41ada17e90ac087ef469293bd58456821f42eb21eb50589855e42e3a0b8292eac2004174a08ad04d187ffc3b9a17251fe28a3543ec615c5043e85d643d6a15c10b8e85604114239c4946ac22b419fa29550fc94fd562ee208ad04d187ffc1a9a0b4d1d028a0e43ec60c09067e87e4c7f8a29558eba87f643c1a38249f2ac5dc413461fff15e2881542d9a0b2d06a682d34740a1f630604833f43f26080d1fe2481561002177105d28268c3ffe2b1519bc877342b9a2839060487d8c620a087d1a4a856042dd2098d0bd0829545f4a0aa104e985cc410961e85164ac24943dc93495840087aa42eb21e0b048585f4c106609730ae585e2413821eb4958ac5dc4174a09a30fff89b942e4a1fa5049287c94740a0c090ee187d8c165a087d1bf287ad42d6a1fb5053a8d052582b09d30f594d056100208ad066a82a542d2a0d6d0ac0877a41ab937e58400822b43d9609cb0ae58774c2fa608330579825cc1a36090b0bc482c4c2eb20b1d0abc8c9924dcb08010bb882e94115a09a30fff8f89418120b4d04e282cb42b9a1f63043e8e6945f4a09d3042587b9444ca1ecb04e58572c3ba617d3041982bcc12e60d1b048585e2416261759058e859e464cb1ec10fd448996100208ad0f5a85ad4152a1695053a835b42b021de90fec4be962e661673050585b2c3c3617890bac87ad416261dc10abc82342734b0ba51b9285e242ce61e7304b9835cc13a61dd30be9820cc109608eb0f058272c16361ee50bac87ad416260b850f8e82e0a6e4b0ba5045685ec41aa20b510f728212c13a60cf305058786c2eb20b13058e87ea27c4b08ad04d187ffc3b9a3fc50596835343ec60cfd0fc987f643aea382585028257417853025851d8566c49713fc58fff87734119137c58bd2875f4184a16d895e2c7ffc2e5a1dcd16e24f7163bba290496e2c7ffc3e5a39d90b964e71613462ec50fff4c7163d36097a90e2c32b416da26c49762c83147cb232c49362c568c11c6167d14424cb16115a1fff10628fae4165a0cab0b698772c2b5633449062c22b43fd6081b04e98774c17960bab19a2cade43ae92345865685a8c7f0a1ea29aa2c32441321254584e9859cc2f112945860082dc41ae20ad10b58835026c8b3fa90501499163ffe0ca705468359a648b0cad06238291c11360a9b0ec385d6c2d461ea304d88fe1614862f85861182fb26f0b0c010ec38211c11361d9b0f8d87b6c2db625a91dbc4961618021f7106288294412e12185864385a1c11361e9b1342c311c2f0e32689542c7ffc590a1dd70ac685b7a590b1fff0b4682a343c6d38858f238c9a2510b15fd0ffe4c2162b1a15d69042c266c3f0d3f0585d287e14108a1d850b6b85fbc660b15cf1182c790c3ba22d058f51857e44a0b0b871c82c2a6c3b7529058f6e835b2620b177105d28268c138a15c51aac49816128616929d02c2e942e4a1f2515ac48816138a1ee49e02c5dc4174a09a30b22879143dc928058bb882e94134637f90fff4bfe613520d6c9bfccabe4105a1dcd0ae6830243ec609c50bc4821f42eb220210f548234263f31dcd0604487e6199a16929f7cc774c13652ef984568268c157a16bd0aba4abe62ee20ba504d187ffc165a0d4d05a687d8c18121f25067e87f64119232210b7487cc276f32c991dd44ade611fa0d6c99bcc2e94115a09a30fff82cb41a9a1f63067e87c943fb232210fc9879741785267990ec8b16418022e591dd4489e618961ee49e3cc7a7417d92c79854d822ea68f325e9155c82e6270f31e1d053e4a1e6177a16830589481e6677216869fdcc7ffc2d9a179e9bdcc5f5455321d9506a04aee63c62158099dcc7a6c3c7523b98b018a6c414052db98be08a6e26b7317a50614820442b2129b98f508350263730bed06b4835027d730ba504d187ffc3ca609530fb14aae618020cad0b34829a459730bed048c8350249730c0112f482e642c321e6906a04fce6115a17ff0ba5829ac2baa16d5060e87f7246730d4b0fa585b4c2fa60bb30ad98f0e252730ba50fd8829c4130a08b0971cc5b4c3ba60bb30bf585aac64731f2d141c85cb2787317710538831c413120b4906044a0e62ee209a30fff877342b9a37d9860485d343ec53bd98fff877342b9a205915ac87cb25bb31e3d041e82fb24bb3094905984e7662b9a2b5894ecc566c4e8221d98f8d85a6c11361e9b0ec38591c64d12ad985038c26445b31e9b0aed896a259b30c010f6d8576c11361e9b0fad85a6c77513f598ae8835025eb3089b0f6d4dd663ffe09cd0f668ad662ee209a30fff82d341a9a3559860487d8c18e60833050d4c5662e5a21599814834327cb30d4d0fb14b96658b20d71164c832c43db63ca9044d8761c64d12c598fad85b6c11361d9b06238211c64d120598bb88268c3ffe0cab055585b4c13a60bb30bf585b2c18121f630ba6822d2733317a50656856e44bd20b990501835a44fd126998b098ea662b261f62954cc32b417aa17d505aa8a9a259331f7106b882dc4196220a8944cc5b4c3c553099860087dc4100e0a070f038226c3d361d9b0fad8576c2b360d7105b887b442ba2) (ReplayFast.packedGroup 6 0x17d30bf587dac3bd61f630bc18be8a7f470d4d12b44be8e2b2609229bd1c31542ba927a38b698774c2d561f2d0b968f68e169a0d4d15514d68e100208ad065585aac2da61dd3056985d2c528536a384d185ffc13260afc9551c5dc413461fff05d985fac71d134a386a182fe249470801044083204150208a71ce18ef0c748632429391c5e94134615a3059185c8c193216c30fa182a0c126e16b70fb18304c3d060cb70ee882f1418d20bf90add876ec11360a9b0f6d8311c3cf625a912408204c2d4a0a1497e1c7d0c161937c397a187ffa4f8716550aea4ef0e13461fff0ad582eac2da61dd306558206c758539c384d187ffc1a96174b1f61c5b4c3ba617eb0b558eb0e3e5a172d1961c3534585122c38400822b43ffe1e15048a8307c2daa174b0ee985aac5e871f2d1bac85cb24e8709a31d0187ffa568708010456825542cba1581059182b4c2da61eea94a1ce90c1ada16dd1f21c57543baa09550b4a8560274870a950aee87752648708ad0fff835b42dba16550661857541a96174b0b698774c735a16ab06a687cb277070a9518814ae0e2f4a080705038226c3d36167b0aed8e60e4b520a1494c1c5954198615d514b482c8a5d070ba505978311419ad3a838ee985d2a5507177104d187ffc2b560bab0b698774c19561fb3040d8820e3e5a172d05a68353471d127038456832ac2d5616d30ee9856ac2bd60d6d0b6e82b0c1645290386558af1262070ba504d187ffc1aa615dd0eea8e80e1a96174b0fa585b4c3ba617d30bf585aac3bd61f2d0b9682c8c7ffb0d4d1d4c4bff6131a1e8d0f1b49ff63eea1ffe9dfecb8742b012bfd9bbe82e9267fb17710fb887ffc129a0b4d0b24830243c920a8898fec274c169521fd845685fac103616d30ee987bcc175632fd86b688bf617ba367c9e7ecb4a42b452cfd864e82fb269fb315d04d9493f619420a989c7ec78441062291c987ec56ac2da60c6a9fbec7acc5efb09d30f454ddf6158a1e5893bec5e943ffe1fcd0f2187a8c170e0a9b0edd827ec2ff60bf9143487fd42f8a0acc973ecf0f43de5367d8ed485a624cfb1dcd0eba4e9f62ee20ba504d187ffc116a0ab50ec4835344eba0c08943ec22b43b520b79040e85a625f7b08010bb885d4416a21581041883022477b08ad1a1e85a625b7b1fff18428257a4b7b1f990f2c4e6f63ffe1f470ac68259a437b0d4d05894faf6597a0ba4975ec32943d4a26bd8544821e417a215f8995ec2004115a0929139e4b2f6108a1f850f1b492f6115a0a990b8c8287410d120bd8668829c27e7b0ba50f4187b141625273d8400822b43c521719049b48cf6490223b89e9ec226c11f52d3d840982fb4576a16469c9ec93743b69293d842c834e2627b0bed0f7e87ff27c7b1e470ecd8776a6c7b16bb0bdd87ee43e092a3d854d87eea647b2ad905f6488f611360a3a9e1ec5b4c17652c3d84c9875d2687b26dd0eee835b2707b0ba5043e857141ab1203d8fff877dc2b1a0d569beec7ffc2c7e158d05eb4af763ffe1d9f0ac687b5a7bbb0c0106108288417f125dd840082e94115a0b29065b82cdc5dbb0ac50ebc4db7610b20938936ec22b42d32085d0b8c4cb7610363eb8916ec2e6443522cdd9042824ea69bb089b0403493762c0638dd867d82a6c150d30dd9f7c85aaa41bb3a690ec34fd761956172c97aec5b4c2d660c7093aec22943ec53b5d8ac082b4c2ba616d30ee9832ac10363eb915e24e576151e16a904974c5767cd21f2c90aec32b42b460a4304218eb024cbb1f710bd287e2414920a14912ec568c3d4616a31fd48210c10a60a07040987a6c2c8d3f9d8f518fea43c860a4304038226c3fb60a3b047482e625b3b3e9d1acec761c3f0e089b04cd87c6c100e391c9f4ec32b42b4616a31fd48214c2eba080706038226c15360a3b04438e8042bf9289d8bb882e94134615d30ee987ecc10360c090fb185b14164a2e1c9e8ec7dc42b460a4d0b26857d2723b093b1a3c4a4762ee20bb305b98ff1418112e1d85d282b4c2ba616d30ee987e2c10362f2c9e0ec7864184608849a0ec5a7411d1241d860082ce43d420d38980ec300447da23450ec38211c11361d9b0f8d85b6c63d923ed86008201c3c0e089b0ecd87d6c2b3631ed86b882dc42d623f589776ca7a475da1e6712da4ebb661da17a71ec64cbb63de609f30b698274c11161e8b1c76c5ee416f128ed8b6987e2a61db0c010fb88a7d42ec21f610bc08782448da3a6d162c835c4648a32690bc387a6c3cb63e6c98b6c560442db16d305694f9b62f4a266d0adc82a424cdb212d0ae34e9b6100e0c07044d82a6c3eb6175b04d8835c248db17f91fd64e1b63d4616a30421881b6104608129fd6c5e943b72310c9bd6c32b43d4616a319348290c188e0bed044d83374147625e89cd6c22b4105615ab0b7a835b42caa3a289b56c7d8c4d5b396906554eab6174a0ae9049282e94158a16a90b8c892b63de615f30b698774c2fd60c4b1796cfae43dc9372d8bff82afc10ce16ef069f8de144a5a29f514c6896a24a5b0c010bd28568c182a342c9096c30042f4a15a30bff8cf34157e08670b77834fc145229f51a16c2d4c3ea6081306238591c3c8e089b0f4d8766c3eb6169b0eed8ede2679b0c010fb885e9419a63ccd1ec685d843ec217a70f33828a43b720a91052d8796c11361e9b040389a12799b0c010fb882e942f4a0cad0ad187ffc168a17450fa28231419de1def048487b8c7e0a0a290edc828542cf6097b044d87a6c16b60cbb04038561c19b6178711a2835c42d461f2f0511825bc3fa209b105a183374191a16a1049c85b3410aa0b4f0f8682ba4124a24289ec6c5e944b6a37850b51828a46d19298d8aed8776c3d361d9b05038e2126d1b17a506568568c53ea09bd0ade823b415c61db9180687ff42ff20c87044d8561c14452f0d85c387e1c1536099b041d827ec12761df505cc8d4363ba208e89286c201c4c32089b1df44c43618021f710bd285d843ec217a70f3387f1c14520a91052d8796c11361e9b040385e1c4689300d8bd2832b42b46))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa3106384a76e6f720c0098edc2734161921db850a857e4154a08789b6dc3004195a1e6904b48b2e265b72f59054448b6e7d52218513748cdca69b72eed0bab4936e100217710f30835841ab120db9cad8303a7eb708ad0bf58206c2da61dd30f7982eac5b360a990b4c82f1c3dd22ff89cadc209c780a2d9b0ee98312a7cb71fff066185b34115a09a30fff8584c2d06216a9e2dc354457712c5b84d187d8c2fd616d30bb587bac40b717830b914fe6e2d3209a90400822b42d320a990f5487ba42dd2219a96cdc574c2be60bab0b4c826a46d35319b8f708e0f2433736eb06b64fa6e13fa0d38974dc92b41749369b84568bbac1ad93a9b86b687d8c17561dd3040d4f26e115a0cab107585aaa4937177105d2832ac135616d3041982ecc1496271b9102830227637177105d28268c3ffe1f4904528dab41a59251b8ad48f3ac1ad9291b8b8e82ea413aa3e1b8650856025c370c090fa487b924c370a550aea4e86e2fc2171106a04c86e3db631e90aed8776c3d361d9b05038791c67d5301b8f2388ee240371f710f6d8c48452e537eb9299856424fd708f50b964efae142a089b0b3d4cfae4b8223b891f5c34ec1976293c96f5c22b43de61df30b6985f4c2b561deb11f9835b25dd72aeb04004dbae3f561581041987f4a55d71699054c87aa479d715e90ac04b3ae115a176f0f778f0143f160c4b1075c5b4c3ba615ab0af9857ac76d70d6d054c8cdae3cba0b2291b5c5dc4115a09a30fff85e343f1a1edf0fef885ae1a5a0d6d1735cb14c1955366b9279832b24cd708010ac087aa43d82164f0f278822c129d346b84d185fac2e361f930fb14c1ae3ba615d29035c2e941a1e1f850eeb4deae4a8a1eb293d5c5dc413460d450f2c8563a475716a504094f6ae7d7a22930f474d6ae106a1db492d5ced04175539ab8b6c8dfcc2c0531ab8ad58eacc17553eab8bb88268c3ffe08090b788218c585532ab8600832b42e2a1f15040f82df4551538ab8fb88568c18220af50b018321c150e089b054d87b6c19f627330526879341769352b860882bd42c06292b84c38766c1ab615909f15c21842b012e2b8f488d8ae130e1d9b06ad4e8ae658221e30f4d8281c63813c2b847a87ffa58573c0504258292c13a608330f95826ac7f971f4d0f964bf2e519608ba9be5c22b413461fff06308dacc479738f30f59826cc2b661db304e98774c2fa608330fb585aac3e960beb0f96877542e461613068e85e0a59970af5060882ed249970bb51c65c33ec51970a9b0b2d856424197089b0f4d828ec2d360a071a3c4ed2e2db224811d3487cea46972e0b04fc4f52e42160c4696a5cb82c4216254b8fb885e942b461edb0b5d8311c4e66081305cc878ec3d36097b050a85a942b4a0879054482f443df1284b860087dc42f4a15a305e2831a47d160a9b059d822ec3db20cd90bb08231418b21efd050c87ff440f209989f45c32b42c760a8704cc823743ff92a8b857a830447279228b84668981279170a3b0b1d8226c15360d3b045d8316419b1208b8456829c42d6615b30ed985b4c2fa608330ad587d2c17d60d6d0b6e857542cba0b229885c201c4217089b051d82e625c171dbb054d858ec17313a0b84568268c197a16bd055a4f02e2ee21fff0b6687734466629389405c5dc414e20c7106a882524181137f3963c82a1a4fe708011b59891cc18e133f38b698a40a47e708ad04d18240c1a060d2292f9cf68c3ffd39f384c48334253e70a950eea4c7ce190e0a870b438226c15361e9b0b5d876ec2f0e15f906518308c10f134f38be9856ca49e7337305f64e3ce41e628f38aea889cc3ba920f38fff8352c2e9616d30ee982ecc2d5638b299b9c201c140e089b0f4d8321c2c8e248106014a5ce2f760a8498b9c22b43ffe0d6d0ad582eac2da61dd30fd9823d4596522738400829c418e209c11239c22842b01387399d987ffa50e70cad064382a1c11360a9b0403876ec17da0b691a514cece19ea36b31e998352c2e961f4b0b698774c2fa60bb30b55856cc716536b385698574c756716d30ee987ecc596522b3860882df43db12cb38fff85acc195638b3998987cb251670c010f8d834ec19760d41042c890724e671f710bd287f2418520a889199c354418113d33840087ffc19ea3e429299c5e9414b6095b044d8266c188e157b15694d8ce12920c709319c22e41972098e9519c32b43e7a0bed1a6e82c1a586716310ac04d0ce1a760cbb1b6e4e0ce3f76087b054d87a6c16760abb1b6e4df4e5ba633d293e9c5aec2f762bd38fdc8221267a70ba5065c85aa44db92dd38f79877cc2da617d3056982ecc2b6639929f69c2e943ffe16c505a682b842f112ad392408285265a7089b052d48b4e115a09a30fff833d456a6315304318fa4c164617230b2e85e0c2baa3b5398fe87daa56a708ad18a982b5c7d260b230b91879742cba38530aea4c54e2ee209a30fff8d14c6326178d0fc68325c125a225386558d68c58a716d30ad54d14e2ee21ff112514e14e3e9608cb0be9820cc2b660bf30538855e419313b938bdc875e257271eeb05f585b4c10660ad305d9876cc73270a7117de831c263271fff067a8db8a7d271deb0be987d2c5525269384008270413292a938fff823d46f45229385d283114108a17569a49c2fcc106608ca9c49c352c3e9616d30be9822cc2b6608b1063849c4e2f4a17c505e882fe266273c390b9648c4e3ffe1eeb13d1857aa6a270d7114a28c48272270c0104038781c11361d9b052d828ec2b36159104c8876645b720b989e09c330c58271fff0b6683554121938138fad8576c2c8e167112408204c156216a5054485f14570533e384038781c11361d9b18124d78e2d9a090c92f1c32b42b4609bd0ade8200a43c72e311aa84fb8e174a2ae30fff4db8e174a1fff14718ab8e2e9627430ee985e142d561f2d0b968353474c528e3840082e94115a1fff0aea877542caa09550b2e85a543e2e2a8315a1856046b461785056987cb42da60d4d0bb587bac2f0609229d31c268c1a960b4b0fa585b4c13a6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15d51549829547c5f0d6d0f4a856026c5f080105d2822b413460cbd055e85af416c61d970aef85ab43b5a17a3063182bd418be288f050085a54451e1f3f136782aac2d5609d30ee985b2c13663a0b10e7c33046aae1fd70fc2829c24d9f08010bb882e943ffe204f05608330415c235570feb87e1414e216b30f59856cc2da609d30be982ecc2de6088b0ac58772c19d61e8b0fb5877cc3e960c090ec185c642daa1dcd042a85cb45df209c30b3282d941a220949047c87fa4177209049027c7ffc492e0acb0b6585b4c13a608b305d98772c3d66398f04968f02c4b2d398f8bb882e943ffe0b4d0604877346aae172d177c87f5c11ca280a9147c2e94108a17dd1d4b8775443ae24969447c2004174a1fff160787cfc1aa608450bee8c43c2b020a550aea8a3ec1a9617210b698772c12e9310f8bb887ffc15a615d30b698774c19561fb30f968883e2e5a0b4d18fc4b03e1002177105d287ffc2c463eb7157b8560415a61ed30ae985b4c13a61dd30b5982b2c19560bcb0fd985ad4169a0c090ee68d55c2e5a2ef90feb823946c652af7840082e9414aa3bb719bb8e9dc176617b31aab85b4c13a61fd70b5982f2c3f0a0c7115bbc2c8412e93377840082e943ffe16b50f9682b2c2d9608e50b698274c3b961eb304ba82c846b2d3a778bb882e943ffe0b4d0604877343c2235570b96859d43fae16650fe5820c4119217d30fb94eede2ee21fff065582aac2da609d305d98772c2d9609750b5a878444c513eb7840085dc44aae0a55139b832ac2d5616d30ee982ecc3b9609b304ba8784416420c090f448d55c3f621fd6939bc5dc43ffe2a37109b85cd43b1216d506048352c3b9a16d30ee5859d2426f17710fff824b477761dcd15eb83022546f080105d287ffc176617b30b698274c2d660d4b05e585b5412ea1735059087cb411ca359695ebc5dc4174a1fff0ec4856243d121ee10f968599411ca3ed690ebc9f2416953ed784008d55c3fae0a710b5987acc2b6616d304e985f4c1116158b0ee5833ac19e61e8b0fb5877cc12ea09c30ec185c84164224bd068285ee42ef135578ad88cfea4aaf08010bb887ffc2b020ad30f698574c2da609d30ee985acc19560cb305e587ecc7f2e1dcd0b66830243d12293912cb4fe5e2ee20ba50fff824b42e5a2ef90ec482394181209491acbc31c44b2f33fb0feb4e65e2ee209a30fff85e343f1a092c974bc57043ba6174b0eea4ea5e10020ac10b6085a6469261dd4964bca02c78162ef8924bc5a54741538978bbc821a2512f177104d187ffc2f1a1f8d0f6f824b45cd63986958bc35b42e3a0898918bc5dc4174a17a504d182024148a16450f2282514144e1fe7060b826dc2f5e0d6f0bb787dbc3dde09ef0b78857c410c620c7061a8b39c108a1f8505f782b5c19a62be7857a88f9a67cf0c5d0ae148f9e42d23de79f538b79e2f4a0a2915e48878c4772080705038226c3d360a5b0aed899ea75cf1d8d1bd34ab9e15a616d30b95832ac7f952ce78bd28c69c7b4e0bef0669876e47ecd20e78b7a824327ecf17ff1cc382f742b561fab0b69820cc2d660c0b0b3587f4c18fa0af519d3820042f4a37a70ec682b5c3cde0c710538878c412a215810f6085d444f5609cf05be82f143c86160318f98a1ca6f4f22db11dd8280c4ef623b899d3c7ffc191a1e6e9ed3c2e943ffe0d53132387b94534f28ed0ad54c69e658e36a718534fa9e2b3627411a3d4da9e174a1fff06a987b943f160c4b0b698774c2b5615f30af58e91c477930a78bd282fbc19a61fff047a88c9a4e4f0c71053887c843d8215809193c85a477f637c7109385b4c15a625c71d1382a62424f16b30b258352c14e226930eea4e89e115a26070b69834cc19961dcb0ad587f541ada0a5d0f74857a412ba0b1104ba4df1e5d8e16d305698971c2d3209a90ac78b71e16fa38ab1a954971e3be60bf30be9820cc2b6608cb14794bb1e115a1ef306a58eb1e2d32171d0eea4cb1e2f4a1fff04468c31c15ae1e8d05f78334c5dd930c784c687ffa418f0ba50bd287ffc14de22470b298334c17de08450f7287e2c189616d30ee9856ac2be615eb11de8991c3d1a3a469323cf71411593a4784568b3ac163a17229123c2e943ffe0cf511fd8811c108a1f851dfd82fba408f0ba50fff8f61c1aa617dd0f728b3ac18963a831d214f61e17de3bfb14c3879ba4b0f2a9306b64e61e76f608ac94c3c22b46df62a07130385b4c2b562b0706b682a543baa0b4b0fa58232c13a617d3041985ccc3d1615b305f98a1f414e2169905d483342560f08011e99859543e9608cb147d85f4c106615e90ad982fcc2b020a710f6085a624c0f16b306a58a3ca540f080104568277417ba0d6d0ad585b4c2d660d4b0638829c43c62158104e0821542da93bfb99fd82b5a57f70b1d0b4c4cfee3b1a212c91fdc5e943ffe088d0f468263417de39f5056b4c7ee16221d7490fdcbcec11593efb8b9685b343cdd36fb845682b4c3fa616d304198352c3f5638fb06b682f7453e538fb84ee89f0a51f70a991a498575241f723bb116d8280c6382277b906e8897276f70bdd04ee835b266f7321b11bdc99ec7af70a5b06ad8226c3b36080706238261c4771217b8f18828c45bb52e7b8544856941025267b860087dc44e6635b90ac88264474360a889a3dc7c6c2d36089b0f4d8321c2c8e23b89fddc97a46db60b989bddc30044f6a0cac9dddc7ffc3eea16cd049648eee437615a29eddc55f46e512dbb8ee6824b26b773f7d0bbc496ee195a0a030b0185d7459f921bb84038281c11361e9b06438761c2c8e32bb85018580c3d4616a31a5dc5c4c6e5124bb86568568c3d4616a30b218310c70d12f3b8bce821743c09273b8400829c418e21751161948cee18160a0b0b698274c15a60bb30f598e64a62771f1b0acd8226c3b361e071f0c498ee11c215909d1dc568c3ffe1fcd116d8280c2c06225d0ec382e1c11360a9b04038311c13f617fb11dc8857417ea0893056648f6e4bea0a369eedc5a743ed12ddb9199856026bb716d71cc98573a73b7) (ReplayFast.packedGroup 6 0x15ab0ef987d2c730e1699054c877542baa171d117f52986100208ad243087854122a161f058f85a7c98c316d506a585d2cc8c316d32230c774cf0c30bb30bf585aac7d5d4861840082e94115a7d210b638339c2b6e1e7704bb82ddc2eee16f70f7b824042b5a50a1355087e146aae0d56b1d0c30043ee217a50ec68790c3ba229d90f518761c170e0847044d82a6c3b361edb057d876ec13f616db12d4879c4156216b1054487bd41a8217c51eee85fd2d5431fff195e87bcc2be61df30b698774c2fa60bb30bf585aac2b6636ef1f5c87cb42e5a3c39043b8af9c1aad50a185d2877dc108a17dd195e9bc863de609f30af982fcc2da609d30ee9820cc176617eb0f2585aac119636ef181f5f486d2421e03059f8c9ba9a431d870bc39548611361e9b0f8d87b6c3cb6267ab490c2e94115a09a32d808240c1a060b030f318258c2cce0a570af7830fc2e7e1ead05d682e8cc58243c10fc28daccf8414221bb6099702f84308012c109d084e1821580ba10c354414e216b32210c5b4c3c565440ac10c2004c782158137e08337cbf8216d306a59ca02bf835d410bb85bf062ee2169533e085b4cc68167c18fff85acc1a960cab063885b542e5a0a0d066f58f0691820800a1e0c2e94146e4dc104229bb029b835ec132e09e1043d7d65c1840085f742e462deb0f75877ac2da617d3056987d2c4d3e1580af60ddb04dd831ebf0ec688f6aed8308010bee85c8c5bd60a990ef5832842fa672c18fa585752a5830af51ef358b06174a17a50fff8354c16ca08e50f5f876e41002584132209d504a18248c185009c306c2820cdea860c20042ee247410ac087b4c2ba609d30ee9824ac3f667d40a3a0c5a54a68216d306a585b5410aa0cdea9a0c5dc4c6830bb30f159f506f1020c08aea0c2ecc3c56588106045d5063ffe0b4d24a09f10415c20d511bd5829c29283080105009f902a2830b5137c058506db021e3117ae5f906c48216d33720db60419bd4e418bd28568c3ffe1fcd04a882d44125e1e430ffa82b34152621dab120c32ac77760cdebe20c20042b026c418f698274c12565441a4208337ac8833557051b511063d361786bc20c76345dd958418b2f82bd4a08148418fff821546bc55041a4408eb9c146e798127c08337adf0335bb053853e062ee21fff36c085b4c2d66164b0b95832ac14e20c7104ca85b54141a092d04c487d32db0308010569878ac2b021e310f2a85c32f3031771066f9ca042da60bb30f159e20418120d51053887acc13a616733d40833845b8e1e4ebd40c7ffc2f120c2d042a82432e5031fff0b598592c2e560cab0538831c44d260d510b6a87d34141a092cbc40c337cb1031fff05188c76a91030d4b0fa585b4c2fa60ad305d9856ccee023de7051b5dc06100217710638829c442f60cdead80cf87c5b7e326ea580c2394b401730185d287ffc3f0a327f12ff968043e5a172d119c9240479fe16d30f798dbfc4b562cb2a480c200466de158116598f0e42da61eb30ad9856ac13a617d31cc38792c3be62ceead00c2e942cca0b651f5c8ba6c2fd6081b0b698774c1a960bab1b7f5d0062b621d8d19e6590062f4e0b9710f18978ab0033ae70b8b8d55a900317eb0b55940063e5a172d0bb88268c3ffe1ecd04e68df6277ff1ea305fa82e1c153609fa9effc2df42c0638dd1665497fe15a61fd30b69820cc3de60d4b0fd58dbfe115a3987176382a642baa22ff84ae835b279ff08010bb882e9413461fff05d9856ac2fd639871f5c87cb42e5a357f060485d3417121f630bc98d9fa6aff08010bb882e94134608f10fa48aa8c1a26367f8f728ba6c18962e970b4c4c9fe10020cab0b5585b4c3ba60ad30ad5857cc2e9639870eea8c8fc2d3227bf8ae085602777f2e1f144b8e65c19562c53140f4b6fe115a09a3045e832f4157a16bd0f5e82d8c174e1d9704778577c2d5a1dad0bd18318c5c7e38bf1447492fe2d522bfc9c5fc200414021695114787cfc7a7e26ce9b9fcb0542d95273f840085acc15960a71066082ad27a7f080105d282aac2d5609d30ee985b2c136621cf055a4b8fe487e0c5e9b1fc2df4182238ab17158580a647f08010af985d2c1532343f865085752487f2c5f10b48fa9c7fbd303f84ca87752407f3e1b0aea4ff7e10020ba5136f82ecc2f661fb30b698274c3ba616b305e58574c2b020a5504ba82c845bce1fd70fc2831c24dbf08010bb882e943ffe2de70feb87e1462be1581056987b4c6d6616d304e982d942d660c0b05e5829c418e2255f0604877346abf0949177c4957e2ee21e8906ac8da7a62bf0a55112f87acc2b6609d30be98792c3e9609950b6a4897e18e21e310baf4b17e2f4a2f9f055585aac13a61dd30505826cc473d2f9f8bd28b27c176616d30b598302c473f1db91f5382004174a2de70feb87e1414e21ec10660825646d3f2dc70b2749a7e10020ba5042285f743baa15c10b4c4b27e2f4a351f0b6985acc2e561db91f538dc7c5bce1fd69b8fc5dc4174a1fff0fc2829c41aa20c090fa68b6ea6a3f1dcb128fc7ffc623e16cd0baf4c47e2cea08550baf4f87e6c5e326e970fccbbc730e281f110f82ecc683e336e910fcdbbc47de17eb1a0fc5a542da60d4b0eea4a07e115a0cab0b5585b4c3ba60ad30ba58efbe7a661dd5054a835b247df08011b7785fac103616d30ee987bcc2c960d4b0ae98b3bc2b0136ef8bb88268c3ffe3eb910414cbbe17562a830ee98cb7259df080105d2822b43baa15d504aa8328415320899047285c741ada2a8304ca4cdbe100208ad05d987ecc2da61dd30f798352c2ba60bab0ac08e61c3baa15d504aa83284562d326f84008dcbc732e3daf18378fabc17662faf0fd94c1be100217eb040d8bebe2da61dd306a58574c175615811cc38986a7b5f22af1f5785fac103616d30ee98352c175636ae9f57c7ffc7d7232389b57ce61c555e3aaf8f4a87752555f08ad1cc38961a455f08ad05d987ecc2da61dd306a582eac730e1dd5154987a541ad9372f8400822b4195616ab0b698774c15a615ab0ba58e61c3baa)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17a50ef289ccc150a2a3d04ed579264c8e1722b724c300447521f70bb24c33d4777d564985d28571410fa0b12bd24c5e847c555a4984d187ffc2d061f4d0fb18564c3c59424985be9d122f89308ad04d1856ac2fd65308ba24c30445f960ad8b224c98cc174944498f9c87b92f0931d8d178685a8ad093750905d252126100208ad0b59823cc18160a710bac87b04143a1fa8bbc4c296c1ab6089b0ecd8201c188e0987348488ee2e713347b26c48226c14b60c87133d8f8f447714d898f6d8311c4cf6362b11dc516262da61dd305d9826cc73254989939982852e31309a327848ae4c2dba0b230b919ca242e861e830fb185fac103616d30ee985acc2ba63992b944c22b413460bb30fd9831cc2da61dd3041987bac17560a1b059185c8c3d067308b444c5e942afa4570b844c5e94a1130a290b38582262d6616d30415878ac2dea0d0ca784c22b4a0622b932184835b413061722ad84c5e9419a6173d06515cc26130653098fb185d0c1ad943098456857742dba0d6cb684c76bc49720d2eba84c2494dfe26bf10af58c3a43ba62278b484c32b4147a5108b884c5774dfe15109869e82fb2c213080705038781c11361e9b0ecd8296c2bb666098acd899ea8c130cad0ad1858e4b0125c090b019634415b237c5044e8b4f2b81317a50ff28ed2a981317a52c048300c17ca1fe5060a8dfaab0130c8704c38226c3b361f1b0f6d8356c4cf57ff1aef885e92bfe31edb05445bfc6115a09a30b9182c8c13061e83046182b0c75356bf1845682ecc3f6616d30ee987bac17566af0aef8c2f943fca0c15129987a42abe30801045687644168e0ce7060b8245c2d2e0a572678587c6100208ad0b1482b1c11ce1db70fdb855dc3eee09f726785ebc62f5e161f18745abc62e460b2304c182b0c1ad962f1854c88bf43dd20d6cae78c79741ad96cf184dd8af4a99e330e905d987ecc10e616d30ee985f4c3de60d4b0ae982eac730e1699054c985c41ada62d11e755ddc6188609f8abb8c5e94195a17ff0b7685e9c172e0d3f045f8334c3b726dd0a1b8c5dc417660b730464830229ae3095105fc5d5c62c261722aab8c8cec497d65719e9e8201a8ae31fc511455e5c6115a2d9b3f38985c41ada62d10434585c61002291b04565f9c6100221fd0ad48f3aa9ce3177105d285e9413460ab72e1882b1416ae1ee50514878942f261f49050a87d8c18120c130b4485892a8e309a3243887d34b2621e130fcc892fa90e3177105d28268c3ffe174d0ec487d8c2cb21f250fcc5dec63ba217a506698790c3b1a17f50f7d827ec2bf61dfb044d82a6c13361d9b0b5d8236c170e0c3b05dd879c415461f690efc85c1410f171b185d58e61c5b3561b18b5987bcc15327b510b4c5bac657920812a758c5e94142a15f90582821e28d63094724688351ab5630b330b59882f29563177105d28268c2ffe16a905628eab4b26208f12f9882f74730e15ab0bd585b4c2fa6168b0b359b4c415160c7d05098e3b2be63177104d18b66c7f367bd10ee987bcc13e632ed0b0585b4c13a60a130bac8222c3d161e891dc95b4c6174a1ef3060587e2c2e3224bf0eec87b92b263177105d29f8c4730e2d9b1fcd8774ccfa17e318bb882e942b560bab0b698774c3f161fb315d45e8c6174a09a30ae287d8c10363f5b3118c774c17563986be18c96a42ce15c319be99a0c2d8630ba5049282ba43dca2e9b054c87e2c58a63986b418c22b45ba632fd2818c56ac17561fab0b698774c106616b30fd987f4c732567d18fd98cea45d357bd18bb882e9413462d9b1fad8774c3ec61fb3062587c944e356dd18bd2832b42b4609bd0ade82f8c2fc608370601828a443c571d186568568c3e0608830f2f858dc9a421d8d05515db46195a1f1b0acd8226c3b360c870f0382fb43c7a1e7d0b0158b46100208ad0ef987d2c1532169904ae8570413a964d18bb8829c4732639f2ac68c7cec117648d1844d82a6c3e361edb0b2d899eafea308ad06a587d2c2da617d30ad5877ac66d60d6cbda8c9c9c10015b5185d285e94115a09a33df08594c19a61fe5040a83054a2a2166d0f368240c3cc608570f5682eb43d7e08452110545462ee20ba504568268c3ffe5a910636829b4117a0b6305d38265c3b2e08ef0aef82cfc2d5a17a30f9f89204108a17dd06238226c3e766991062f9f6441a960b4b0ba587d2c119616d304e98774c2fa6083305d987dac189616ab0ef582fcc3e5a172d0b9185a64169a17830f3c8b86afb2308010eea857542d2a310f2ac8c29542b01659184008dacc4b8e24fd0ac05a64610020af515e487f5c6d6625c71c7985a64153215b3055485f4c45661f4b1a1f899aab523080104569a844ac225f110f0a824541a4e1617048b821bc2c3e1e1f0b8f87a7c3fde16d5124082bd43e962bc90be987b5c2b6620f2af88d5c44192e1e77193f8e65aae230801045692c443ece09010ad694282962308010bb8822b464de1e0106788795c2fba58e129708352c3e9608cb0b6985f4c106615ab0ef582fcc76d561118f1f878dc2fde0d6704ab822fc137e3bc8ab08c2e94108a1d9f0f2b877dc64dd6a1185d297044108a163f0ecf8795c3bee2e1eae08c2004115a68110f0a824542c3e1d9f0b6a85f744e856811a8088325c3cee3bbea808c2004efc26fe10fb382404a1416fe1970f9db843cad77e18456856b477061e57170f5ef861002177105d2929842d021e810ec882e4417e21747040b82a5c132e1597042b8315cd2c20b6725809cb8483c26ee11dc193b8283c30ba50422955843cad6ee1bb7093b86f0821e56bb70c7ffc2fba3c9b13a187cb42e5a0d4d2bb087c5ae5c32be7058b54b86115a1dd50aea826542c961e4b0b698274c2b5609f306b682574153158e1845687ffcd6c21dd30b5587cb4a6c217230ef585f4c3be61f4b1d6355d86115a09a30fff8e3ec3d9a3a9ab5b0c22b42be6174b1d6354d86115a09a3068e8584c3baa1f4d05a58274c3e55556185d287a143b0a0be731d08579ad2c30ba5045687e1414e216b30ad985b4c2fa6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa0f31fc831e4ed320807060395c6411360a9b051d8321c110e1d990501823742bf963f9abec8573c3c863fbb166e87a8a9bf3785911dd8de9c45b616030501889743b0e0b870bc387e1c11360a9b0f4d8266c3db60c470bcd820ec3b761e5b049d89ccc42ba1591317c8feec939162f986008203ce9f21fc10be085f444ef974f98656828447bb62712a27cc34642b467b79347cc7f8cf0b20c2f0f2187a8c3b0e17870fc38226c3d36099b040385a1c12766758bdbcc2e9486f215ef0f278d55c6f4e0cb9385450de61002177105d287ffcbf720881064082a0412c20b610bf887fc4184e15a70b0082bc43b8e78591aab88eec6f4e22db065c87d1c2e4e160305018263418c20bc90fc2833d43b7a1f7d112e96ac4d2c21d870b698334411361dcb0f998311c2aea1dd31610857342c167a31126d57ee6174a1fff26dc833941972164f0ac782e3c166e09e70ec78d55c6f4e1f570fc78263418c20cf51937536e62ee20ba504d187ffcad720a450b2287914128a1fe704db85ebc2ede16f11dfd8de9c17920c61106355ae6174a1fff395c8d55c3fae0bc90630962a2e5730ba50fff922e43ece15b70f3b8d55c6f4e0d57043b82f243f0a098d0630833d4d54148b985d287ffcd6725b39063c959a43b0a086f05b78763c799a16d705e483184ebd15b39abec964e2d67308010bb882e943ffe1e8105c88205c6aae37a705b382c5c1792098d0630833d4d2c159398fff938e410de33b531a485b5cf072095104c683184d2b14e399aab8de9c45b616030501876f43efa3fa90ec385e1c11361e9b0f6d8311c3cb62733161085644132208e10b089af62f073080105d287ffc17921f6519e682f5c3eae30e90fd98774c2ba67a4938d855f66100e23bb044d8573c3b0e3eb4b5ecc2e943ffe5ed905e4829941aca1f6505eb87b5c3eae08d7187482ecc2f661fb30b698274c3ba60c0b05859c6c42eb20b190fec57b6610021fff3fac92b2410c20c610bd082f5c3eae08d70aeb8560419ea0ad30f698574c2da609d30ee982ccc14e60c0b0655832cc2ee60b0b0fd98206c7d5e3eb906468a012feb31fff2c5487b5c2bae594906468775aceb30ba50fff825dc3c3e15df061f830bcce920a4f344c8feec12a21dd1066785c3c2fae1f39063082f24131a69599e159a58292b31f7106568568c41f60a4d0f26830bcce923dff0f2185f443d461d8705c385e1c3f0e089b054d87a6c133608070ebd827ec2d0e0b7b14ed8f4742c060a9d0fca5e1663ee217a50ad1831e4acd20b8d0526859343c9a16a704d382a5c3d2e097706b78787c2bbe0c3f0b71876e4b03275190b879e664fb33359d0f5185a8cda320807044d8321c5b3a0a02bcccc3004ed32080718858226c3df60c870ec38280c7f3a0a210410877d2ed333e19044d8561c99321e9b0b438580c14063fa905c387e1c1536099b041d824ec93914c998656878ec2f0e1d990b5188d1419ba0a22b44cc32b42c060a030f7e8fea417da0b87064e82a74153609fb1e8e55c661802080718858226c14b60a3b06438761c3b320a031fce878e42f821690b68cc96ec40f23478ba8cc2e943ffe1d85220c8339415ca0cb9045c8293c199e3dff042f833d48c3256190beb83184a43156198bd2828a4ead14619852d8356c11361d9b04038261c678152198fff82634a06236b31cc39b066503e26070f9685cb42da625f2a20cd55a4b5d27fe8ac0cc7c6c2b36089b0ecd8321c3b0e1e071b225ffa6174a17a52b748293c158a16a938d88774c3f661ff30b058312c10363eb90f729d7a42fae0a29180e997a43d5d75e98fff82634b86165e98bb882e9413463aad069282c943f320c090fb185964497e319b0470876f44996085eab74c7ffc7bfe085f26b496522b5d3080105d285e94115a0861063085e842fae1581051482b4c2ba61fd3180e85b4c3ba608330f5787bcc2d160cab0fd98206c3f56398731b48293c158a16a9170e87c641a4a09e904028a2741ada158305bc58da63ffe3dff042f833d46dde4d69864682d7aead337c10600555a6100230e905d987ecc2da61dd30f798574c17567a4920b4c2004115a3987117e85a644a360a98ab34c2e94e6927ac92394834643b0a5268a534c7b84b2621f98a934c5e943b7223bb1bd388b6c2c060a030ede889743b0e1787044d87a6c3db60c470f2d8b084c89261c905d287ffc6aae273338549a6a477f60bd706ab87f5c3eae15d70f6b87d1c16ce08d7067a82b142d527ca9187482ecc2da60c0b131d85d62b3531ee12c985a6a6174a1fff05e483184fd5223172c545faa610021771064082a043cc215a70ee382f1c40420c0b050585b4c13a615ab04f98e61caa917ca98ac88264411c2161110108302c2da617eb1f5c8bad2b1531fff04c6823d4b6a170a985d28268c3ffe0d6306338597c146e0cf505e483184131a5b50a394c5e9492520a8f0adc88eec45b6160305018deb47c320b870fc38226c1536099b0623820ec12760cad28e488b729253080105d285e943ffe1db911dd8de9c45b616030501889743b0e0b870fc38226c1536099b0623820ec12762c212be496f2493927bc90f878583c2fee09370ffb85b9c121e0c0f05878271c170a098d056287ce43eea0ba10fd094b22af930ba50fff82f24f79349c91a6d56f26174a1fff24e487c3c2c1e17f7049b87fdc2dce090f060782c3c138e1f390fba8d36c170a6ec90fff52726195a0b9928e4ce664683961c9860087dc42ec21f610b485bb26131a5cc915e28c43ccd930cab22c485aaaf5930c010fb883144e1914ac99aab831843dad52c98ac08b8742cca310ebe64c84642b455cc985d28599416ca3eb9170e85fac143616d3041985acc18e63992b864c30043ee217a50f28828243b723a3ab7a4c5dd47d5d4f498f2185a1c88821ea2b3a4c7dc42b460a4d0b26830bc3c863bfeb9a4c5e943d7220fab1a4c7dc42b460b450fa28573c3c862d04baa4cf0ace6015549b178822b2ca931e430f51894143bf15949bb2487ffad2930bab0af597922e293) (ReplayFast.packedGroup 6 0x1f310ba082ad43d6a0c7505a690dc2f46b09830f419f122d46b08010bb882e943ffe7765201a82e442f220997042b8795c162e0d530622821c4b06b16b304d9920d62da61dd30bf585aacc1094035840085dc4174a17a504568268c3ffe6e550b0a87854122a0d1504b68349c122e1fb7043782c7c2d3e1f010bd68767c171e1fef06308354c188a160f11898af1419560aab0b55826ac2da609d30ee9820cc1a660bb30b798222c2b161dcb0bf585b2c3ed61e1b0ba58292c15aa0add3caa975543dca1f390ba782fa496aa5b550fb18cda42b9a09930f3a85844162209490682822bc10320ca50ecc888f468655b558fff83534a2a94b5584d18773c17724c95040c9ca54115d5d5585d28268c2b8a0ac50fb18cda413266a64bcaac268c74fa087d0fb182e4c66d15155843e87a0c162541558fde821f4f8926a64b72ac2004174a1fff0fd08318417425c5506a98599416ca08e5057287afc3bee1f3f1dfe5715610020ba504568268c99ca15810b14878a412520d29059485b1c19ce15b70bdb82ddc2dee15ad0fd6824dc3bee0b37043b88c4c188a2bc5065582aac2d5609ab0b698274c3ba6083305d98342c2b161dcb067585fac2e660a0b0f4587dac3c3609b305259f05418ca09650f9c87cdcd22a0c79398a82b74992a08190b5b9ca562c0a1e050461830c43c461f6315ac95922992b17a50ad1876641476163b0f1d8226c15361e9b0f6d834ec197616bb04038311c3b76170704bd85a1c4e6608592b329be14142a3e9b1a145cc562ee209a30b9182c8c2f061da3043e82d643dc20c090668821c414620c310be15a4562f4a0cb712ee82d443b62291d0b02858442d6e081906528e0cc6866089b051d8766415ba690905918581c1686099b36785f0562ee20ba504d19af943ec64015065b89774158a2bfd05a887b942cb21f351d8d83022802b09a3063c9a9942f0608c30ec98264c2e4616b73c3282064a7c96be585d2821f42b8a1e58a9f2c5dc4174a17a504d187ffc15ba08d50ecc828ec3c76089b0f4d87b6c12f627333572828543c4a249b0f72823c43b9a15c506689a9943ec608713d72c264c12921d74b572c5dc43ee217a5066285f142cb20a890f708792418114ce585d287ffc15a615d30b698774c19561eeb0fd98206c3e5a172d27b28a0e43d7e0c4511f953d96621e0c5ebbb2c2004192e1e770b0f8e65c19561fa105d08c5b2e6cb0ad30ae985b4c3ba60cab0fd98206c6ddd4d658b0f90992eacb0857215255596516631e90ffe51596174a0b851741565962f4a0a2510fc525962b461f1b0b4d8226c3d3609470b238204c2f4a1fc5130255996195a0d43189e8350c1286177cb532c22b416460d2311f9820742f054265864b879dc3dbe1fdf0b1f8e65c44a61f9eb232cbff43ffd4465aea299092f0cb08010456824a41a5217d90f9b54196fe8a7fa531928311aff4b0cad33929429416da45a50b34825f413320a3b0f1d824ec11361e9b04cd87b6c3e0e16870fc389ccc3ffa0ca317c08208c2bf945a58bd28568c864a089b05ad8201c3e0e1d990f1d824ec3d36099b0b4387e1c19464e2504118204c438a0ca51a198d8f43e2208910f5850a961002177105c885e44132e0b67058b87ec4894b16b304d985b4c3ba617eb0b5595212a14b0cad0ecc828ec1276089b04cd8201c3f0e7bc4ab92c774cc60967258bd28568c3c86084304098208c2d4a27d33192c226c864b0a3b0ecc5f496126260892a625b496115a16550aea85e7412196525845687ffc11ea08551ccb832ac2da61dcb0f15833ac2cea33e704865b896a0021ffea712c5e94195a15a30f5195f141946099904118308c2c76081305f682a6c3f8a167d06838351c2b3a09f513025909610021fff1b59883cc18e20a713362878c4176615810b6982704195616d5050685cb2af8b0cad0f21825a4f78b2f85065156f16115a1fff0b66821542e5a0cab0b5585b4c3ba6082b0f1585d2c7e7216f5242085e742ba959c585d28599416ca08e505728fae45c3a17eb050d85b4c106616b3063999b1618e2534505385eb16115a17ed0521835b419460b43160958b1615a615d33e62c5b4c3ba60cab0fd99d31610363eaeaa62c2e94130a093106385e31617a21648ac62c7ffc191a1e8d206285e9419a616dea062d4c142dbd7f458ec694c12be8b58090b015bd16115a264711de9a52416460a99058e973c2b68b0ba50f70827142f1173458ec69f112a68b08010bb88e76c78b60c08aea2c7ffc2d6609b30b698774c17664800a2a2cfa9c46f57945841182212b28b17a50ec385e1c11361e9b0f6d825ec73057e45956c90912bc8b1fff04c683234194e7444ab22c2e94124a6c3105748ba6c7d720a9931188206aa48b15c70b9e8bbb2848b2dd906565f116195a33fb0f1e820f464797445865698e143c7a083d282282fb2b08b1e430ee893ac4154570459f4d8204aa08b2ad90eeb581163ee217a50ad285a944d796f858fb885e9413ca2ebcabc2c3004195a1d9905cc82864183231b8a5c2c7a8c2d460cdd1e3c58e165dda1dd6a1c2c5fb418aa0d6caec2c20042ee21fff04b082d843fe215a734c283234114d69858fff8229cad0a16cd042a8fae43cea1feb04e982f2a9d0b0af530849ce22ad0b1fff0b66821542e5a21210f3a5aa1615ea267aa542c7ffc131a64852a4285fac103616d30ee98352c17567084aa42cfae4c1096485865585aac2da61dd30ad585d2ce10b39872842ca7cc555d608584d187ffc3e5a3fa30b965bc1610025b050fff5dc16151e0c61051b59c16181e0c61056b5ec1618c20d56ad82c263417421fa11dae5cc16b0324304a982c56c45dd96305853587f72860b1f710ad19e014a80a7349052282d14118a0c27040b856dc10de0b6f0477857bc940a166f37029f664141d6e0585d287ffce80216d705e48263418c25204ad02c7ffc131a5204a502c2df4182239aaa902c2e943ffe0cf52ca48cbbc15ca3987140f8af12a80b15a30ff19e16492b178058ad1913e4d1f20cad0ad1937e43dc6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa610b7085a5415aa179d06b687ef4c4bb1eb505a68353418127ae50fb153176100208ad0bff87ffc9f3a1e15048a826b42f5a0cf506308307c578a39c30b5595c9415a94f9d840087ffc19ea1fa105d09cd942b0217710fff82cdc14ee2bc50b668215419560aab0b698274c1766082b0f15859cc2dea0d0d0ed8828c418120b4d2da250676100208ad0fff90a7413021e29049482cdc19ea529d254e9aa76b78a0a76a54ec2e9419721718a94ec7bcca7da15f2a14ec2e943ffe789d0fab87b5c19ea449d065c8b87a893b5bc50eeb5e276100208ad0fff9fc743c2a0915067a9fab42da97f1d8fff9dc7419ea446504275dc763ffe1f75197794814a5997b1db60c87ffab63b64651e1594c72963b17a51df58a5caa63b0ba50fff92fd4989a5a1d0aeb8257c3f3e0b170ff7821dc18be165f0b93831141aa636b3270e85b4c4c0e2cb312d590c229c3b0bb30ad585fac86123eaf186e8e3cab43b08010bb882e943ffe581d0b4087a0417220bf104cb8215c3cae0b6706a9831147706208aac0ec2e9413461fff36f68258c18ce1ebf051b8354c188a23f30f75857ac17d616d30ee9820cc176616ab0ed98e2caa7db16d30ee982ecc2fd616ab1b775b7b62ee20ba50fff9a7b43fe215a704b38354c494569ed840085dc4174a08ad04d187ffc9aca4bad04c0858a43c520d29059485b1c2b6e0b77048085c042b5a1fad0efb8355c166e0d53062288c4cb75a2bc5065582aac2d5616d304e98774c11660bb30ee5833ac2fd61733050587a2c3ed61e1b04d985d2c14e20c71393682b748ada0cd10478827143dc20b59043e87d8cd4ca08c30fa1822c28adb177105d285e9413460ac505a882de4b6aa0c090f1187d8c1a920c313c1685adc3efa0cfd0f9b82064194a632511f55c9b62ee209a30b9182c8c3baa586d0f4182d44e0da1f631551830242c6a47acac36c2e942f0615c5398a5c1b62ee20ba504d182b143d060b5105ac87d8c55460c090f1a91eb6132609490aba56eb6174a75ad049b52eb6174a1fff2ad687f5c3c6e1ed719778354c6b462bc4bad6c32e4a02155ad840082e94115a1fff375687854122a1d9f0b6a8354c188a7ead8fa58d3cc41e56ead85d2822b413461fff3e96832f4157a16bd0f9f8593c1aa60c453156cdacc100270ad2e56c5b4c2d662cb3063885ecc13a60bcb2456856044fe62b76a456c5a544e7d70ad8400822cc17661dcb3396856042d2a16e1164b8dcfc7415672d8bb887ffc14aa09750b3a85d2418121ee105a68eedc3e597d2d840082e94115a32ef39268253ce05a17650472821943cca3ebd05c293394578a412d865582aac2d56281f0b698274c3ba617eb050587dac3c367c2d055687ef4143a3f39256685d62f85b08ad0fff835b41706179d05ce9e0b41a9a5648bc16c268c3ffe1f630ae68d1aae05b080105d2822b4b40a52cd0b3282d9415ca3eb92e648b8742fd61feb040d8306c2da609d30ee985f4c2d6608f306058352c4c0e0b0b0405831c4ad9a0d6d062a82174173a16d50b4a96ac42b021fa90f7082c842cb21fd90fcc55b36100208ad055687ef47e7248492566c29542dc21580a966c5dc4115a09a30fff8dacc88ca2bc5065582aac2d56281f0b698274c3ba608b305d98772c19d617eb0b8d85ccc2d961f6b0f0d826cc2e960a7106388e64ca29a0aad054a87ef47e7227f3052a85b841aa23c0b29ba87ad41812087506a68352418621f6305e187e4aa29b080104568268c3ffe0d6d05c183154173a16d50b4a85604c9a20b212b24895a43ae9724d85d287ffc1aa60c4521848ee0c70e63172a626c5dc4174a08ad04d187ffc148a164506a28209c144e1fe7060b826dc3b6e17af0fd785dbc3dde16f10af88218c2cc60bef0ac7829bc15ae0d53062296c342da60ad30ee5856ac861235a30f96946343bd617d30fa58e90ce31b3d3306b6546362e460b232646822b4851a1fbd1d2182c7416961f4b04e985f4c2e660a0b0ad982d6414e216e1066850a36115a0d6d0bc18ed4c7a654c8d8400822b41306208b06b685d442af23d33062e831542b020b4b0fa58274c2fa60a0b0ad9831c416420975069a824d416b15b0d840082e942ffe1fff0b598302c3f160d4b065585dac3dd60a7106388f01474861f2d0b9687ce41972094d06a78303c2d9a57f5056e90c242dba1dab0fd58274c10660cb305e582dac3fa60afd2606822c411420b2104ba828d42da94c0d8400830042c62273b0ac08273c168216e10f6082d643b7a6ff524b28350418324c94b7fac5e94134a09fd2ab255fd62e461dd50bc182cd42e6a157905ac52fd610020ba50fff97bd4104e1fe704db85ebc17de0ad706a9997d63f420ba10ac082b4cd3eb16d306558fbeae3eb08ad062e8315415aa0a3504ba57bd61002177105d2822b43ffe667504408320415021e6104b082d843fe215a706338580416020af104f88259c3e8e17270ee38354c188a568521ba952142fd61feb040d85b4c13a61dd3056587bac17960bab218482c8ca6ea0d6d062e831545cc15375854a87ef415694375865582aac2d5616d304e98774c116615ab0b9985b2c3ed609b30af590c242e460b233d1a8334482aa0871055a822c4152a2702b33ac2004174a08ad0fff9a8d43eae1fd7051b878dc1aae1ed705b382f5c2bae0d53197788c4c861272b52d5a85d9410ca1e650bc28c43cc10a0cab055585aac2da609d30ee9822cc2fe617330b398282c2d961f6b0f0d85d2c936a0d4d143c835b418aa0ad50b4a8560411a21e21049096d14523949b584568268c3ffe1f630ae691ad41246346b0bc1833f43f7a0b1d12de51ad6f8921fbd2a9a56ad64e861723295a82c8ae56b33f30bf554ad613461fff3a5a85b4c19561f2d1ffe85cb2e96b08010bb882e94115a1fff0569822cc17661dcb1b7782aac13a617330b3985b2c3ed61e1b3d1a90554aa6a0d4d0ae28a1e41ada165d062e82b542d2a1581046887884b68a267d0604554d6100209a30fff87d8cf89215930ec987d0c11860a95056a834842b02) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9e50ef285a94194a0aa526b18f6ac8dc653631b598981c2da615ab3d8e90b8cadc7095f1be58243a8dc7080105d2822b4120215ad049b87cdc117250a0a171c7dc42b461fff29b18dacc71e61eb304d98274c3ba61f2b0b5587cb4129a476304098311c3c8e089b0ecd82f6c3bb60a8904089e3128ec71f7106099a2243e9a09470b448cb6aa6c70ba50fff8794c12a60b6505729350a9ac71f710ad19a424100e0a07044d87a6c3e7609470aed85cec2c8e0a89062c8204cccc668892d8e5d98e2c464c62ab31c786417d966638ff08df128cc71fff05d9831cc2da6083306558286c7d72172ca131c7ffc3e5a36b333645b18ef9921602a631d418c2d8e0ba73c318c9bc2b8d7863868c9218cb38a0ca6a431d6f14194d7063ace291192a0c76da30bdb87c7c9f46173d19378783a9f470ba535d18783ce6025205065c8caac2f1d6ba385d283464fb4643a322328287a874759c5050f5f68e11ca5da3ade28287adb470ba532c19fc8c2eca08e5043282e14130a1f8530519c70ca1464e85367e90ef414b25bc515e282abc3f9e65c3065585aaca0ca09510be882f442da61dd30674820642c326e49045985fcc1a1609b30467879242f321fb105ec82444116150a3ade28343ac147173d2de2881aafe470ba504568268c3ffe79430f298254c2cca0b6505729ef0cc2460add0b9e96b0c9a860cbd0b5e87af42d5a1f0f2ab89ed0c15a616d306058849c915a0d590f7096ac2c247080104568268ce3861f632d0096714b9922e1d26a185fac3fd6081b0b698274c3ba616b306a582c2c3b160c8b05d5831c417720d0f27428213c2f3e56cd06b687e7410ba0b9d10fd85b54155e169528328560410320b210fec8233af78709a3052c96b0ce3861f632d0096714b99217eb0b6985acc14e2095106879970e2f4a1fcf0f21831a4178a2e0b05fc5c70e115a09a3055e85af43b5a7ac3068c85d7c10aa3f391a748774c2f957ac3a53087c3ab587177104568268c15ba173d26a1832f42d7a16ad0f879ed0c15a61ed30ae985b4c13a61dd30b59823cc3de62127245682f2c3f660a71063885a6410d20b51060482d246abd7b4384008971c2d320a993da8856cc2fa61f4b0aea87754194227bea6a1c268c3ec62e1d0bf585b4c4c0d79439b599a10cb886404321de9b90c15ba173d0f878cbbcf6396e43a6219fef42f4a446515e285aaccd921dd30fe7826cc3c860c6905e2829c45c164d70ae21d55f4b0864c438f87911941a1d544393038e3cc2da6446104d95610e2e7a4e84b421c22b41346326f055e85af4db054043857a82df4be8a1fff056e9091471e608070503826cc11361e9b0ee9823ec3ef616ab041a87cb4129a2ccab6c1c5d7c9b07085510f45d60e16fa0c110bda5960e10020ba50456878a412520b77048085c042b5a1fad29819aa741a321f853581832e411720b370f9b9420c578a0cab0b5585b4c3ba60d330ee5820ac3c560d6b04d985bd414ee1fff0b6682154908239db1b518c7eaa1070877057a82df418224c0904fe87bf48c12363f056e83264424e64610af95ac0ed542273d056e9bc82a6070ba50b3282d9411ca0ae51f5c8ba6c2e32081b0ee9829dc10aa3f38ac81c22b41346166d0f368340c1606096306b18319c2cce0857052b827dc2bde099f05d6828dc3c9e78033901c337c10aa48411f9c878ac12561dd30b698274c3f6616b30f6999b12f0070d19253082b74848a080706038281c2c0e089b054d87a6c133615bb0b3d87bec17f61fbb0aed826ec4e6608010fb885e94a5fa0ad30b6982ccc2d661ef306a5829c418e21699054c8775412a21ec10fe882aa42d52395d06748325419a21e430b44877e417f20a89043c827949c821f23054254bf64b8e61b10b4c85b4c3d526e40b67ec2e94115a09a30fff955f42cda1e6d04b18358c18ce085704fb8267c175a0a370f278597c19ea5d7d25be834643f0a0cb925308dacccfb94b7d8fff8337c2d9a08550b968f9a47e715d7d840087e841742310f0ac0555f6174a5d3d0bb2821943cca717cb4bec7e8417421580b8bed76f478561771373e877c417e27564b73ed29f415ae1fd706ab87b5c3e8e0bd70aeb9652489394a7d85d282e14130a1f852e3e931f4d0f95c7d8bb885fc4bb094c7d8bb88268c3f1a084d06268298cca4a0d5eb43ed0ef4c0fa17af058f88b0ac0fb60dd2fde9fef6b78a175eafdeccbbce6ca5bbca7dec2004115a158136c0879542f3a3f38addec2004115a5bc515e28213c14ee412ca1dec7fbcb78a179eaeded1cf43ffe08f50400986f415ae1f570feb8355c3dae1f4705eb96d742bad61bd840087ffc3f420ba105d8932f4e57a74bd0ff7821dc2e4e158105698fee44ed172bd8400822b413460c6d053685d8c2b4e57dca65ec2a9ceec974bd8400822b43ffe40bd048a82c543c4e17af060f8af142d9a2158a05edbcf4104e09b7206e5bcf61002177127ce8258416c26984a39ec20042ee21fff0bc882144162e0cf50f8b90cf62d9a085518ac574f6100217710fff984f4172217910ef882fc4132e0b67058b821c419ea5834b09ec5dc413461fff361e85e343f1a084d062682a9c14c60bd70fcf834b419ea16ab3bb28774c13667c3d86af95314ca496c3d8400822b413461fff31ee831b414da0cbd055e85af42ec615a70feb8593c18be0cf5315687e84174257dda7b285602cfbb0add12e38e3cc2d3215b30f5485f4ccb2272c0b1eec5dc43ffe75dd0bf885c9c19ea5d84baeec20043ffe56dd05378575c3fde0877276e87e841742158105698fee42da608f51fae53b76785644650bcf55b762ee209a30fff97d74148a16450f2282514144e0c1704db876dc2f5e1faf0b788563c15ae0cf5206e82e94c1ba0d19065c8891c15ba20dab06ed6f143cdd40dd8400997d43ffd5f5d840087ffc833a4c5d0fab8355c3dae0cf52daeccbbce6ca72b53d24820042ee208ad04d187ffc3bae2bc50b668e70c10aa0cab055585aac2da609d30ee982ecc3b96082b0f1585b2c2c6616f52420834341242) (ReplayFast.packedGroup 6 0x8ad0fff8981c4b8e16d30ad5833ac503e172d2d5582ab474861f4b0be9856cc3bd60c71059185c8c2c1a0b1d0be18281419315aab845688b4c1ad94aab8fff83464e3965cab21849f2aed3ea15aaae55c5e94115a1fff31158981c2da60d0b0ad5833ac503e172d0b6696c7414b2542b34848201c2c0e089b04cd856ec1376592b05568e90c3e9617d30ad9877ac14e20b230b91825442f860a8304c185fe4139e087905e2857e2b2570801045685ffc1ada2a931f4985d2c3e967f5105918774c2fa60ac3062e85c2c189615b31c498f01418e20b212579588ae115a0ad30fe985b4c10660d4b0fd59ff2aa85708ad0fff8981c2da60d0b0ad5833ac503e172d0b6697f2cff973a4312c357f2e100208ad0bff85d2c3e961dd30be985c2c189615b30ef58f01418e20a71059185c8c1572095132058273c4e7609830be18e24cfea20c5d0590820e2e3970ba512408311c2c8e089b0f4d828ec2d360a0734848feec3b32347905cc95e14139e37bb0ac78353c2e5e1f390f7287e2c189616d30ee982b4c1366273abc65c5e94115a538b0b2982f943fca0c150669892044a660c470b238791c11361e9b0ecd828ec2d360a070eed9052c6d66664b053682e9c3e3e1f3f35428317cb43a794b3dc587c3af29717dd1c79856cc2fa61f4b0aea97e4c3ba9414b85d2831147b56456505cf8359cd2123fbab325cdacc63566c4b292585b1c2f6e6a85043b5492ea886430905cf8359cd50a095eb625c30d4a53a504b3d8e94814e49a0add05cf8359c3d1e34793e965412e100208ad0f14824a42d8e17b70efb96e2c193209372d0e9ee2ed2123478adc5c2b742fba09371a3c9a7b2a717080105d2822b43ffe76633a1994bcc3c520929069482ca42d8e17b705bb824042b5a1df706a983114b01617dd049b93a1410ee231315e2832ac155616ab0f55826ac2da609d30ee985f4c10660bb306858772c2fd61e330f4585b2c3cd61e1b04d985d2c3e160a4b0638829c43fa209510bb885e943ffe5a1d052c9902c196e0b5104f08302418621dcd06a4825242d6e460b0b6a9b82c156a1eb5043a8353468d6083905a18788c3e6e0b79065282064198a7149258e5b82e134617ff053e8244c3d060b78a305c2e94134617ff0faa875d43cea1635051a8fcf43ec60993067e8348c157209790f725902e2f4a0bc50634974cab01717a53979830d4a53a2313064c82c8c2e4609372d0e82964578a0cab055585aac3d5609ab0b698274c3ba617d3041982ecc1a1617eb0fb5826cc3e160a4b0638829c4c3e60cb70bc182f1418d20c1316a5587ce2ee20ba504d185ffc3d060b5104bc87d8c18121d9304c9825243dca4af3841c82ae2e5e74e85043b54bce174a08ad04d187ffcece60cbd055e85af4174e1f1f0f9f8354c188a36b33bb98e3cc2b6617d30fa5857543baa5f9327428317aeee7080127428317cb95a08b305d98772cf2e64d730ee9826cc2e9616d5052a8b25c4fe54d738bb887ffc3d9616ab1107822d2f2e708010bb887ffc3eaa169504ba856043c220b210604831c4169a34fcbb39c2e94d46640b30472821943cca09850fc2831147b56456505cf8359c9d0a095f26728cbbc578a0cab055585aac2da609d30ee982ecc19d617eb0b658786c2e960a6b0bd2822b4195a17ff3e9696f14178a0c6918858b82c7a965ab320d987f743b3a0c5505ce85e7417da16d53c168350c12fa0c950609856744a96089b0483506ce115a0aad0ff682074183a3f3905e1822d4162608753c1656ace100217710456832b4134615a30fff82d341a9a0c091c7e87d8c2b021e930b4a8204c2daa1d7d062a8a12c1ada17ed05f6502ce174a17a50fff9b4cc1aa60ae51f5c82e7c1ace73012e6485fac3d1e0b2f0b6993a142d664e33298e574ce5c167a32b699cdacc63563987218482e7c1ace1e8f0bd293a14a63a095f15e285aaccd921dd30597826cc9c670bc50634829c45c1609513d19c2fe412862d4ab519d80cce0260ba50472831141ace4e8504af8af1465de281eba19c2e94115a09a30fff82b74c0665bd30b6382e9cafa60d66b019c2e94115a09a30fff85edc3e3e0b9f2be9c354ccfa70c451b599c62447955bd3840082e94115a1fff27c991594aea61e29049482ddc120217010ad6877dc196e0d532109821dca53a0c99049b9a424100e0a07044d87a6c128e15db0b2387dc4134615a3388994c7410ee2bc511898fb8c195616ab059185c8c2baa16d30ee982a0c3d060855045985fac13661f63063887a4c118608130458875f43c925965054455d4e3ffe735330098dacc71e62607171c826cae6a7080105d2822b413461fff0b56876b418c61f3f05178354c57262dd321318dacc164617231c798981ccd921eb30b6985cb413a6158b067588ce43d161e4b0aea87754181a17c3202987c3cf6860c6504b29614c2d2a15810b18832842c0a0a79064c5614e1002099513498570419320c050ebc5014ebf267113062f57e4e100216952ac853e4e174a08ad04d187ffc18f24593053685ab42f461f3f06a9831146d6638f30f59876cc13a608330fb582fac40b54593840082e942f4a08ad0ad187ffc92266f130f14824a4120215ad0efb85adc1aa60c45210994c7410ee0bc5294e88c4c19320b230b91824dc11860a8334848b16c100e0a070b039444c1826089b0f4d8266c2b7615db0b23826ecc08a0812b789d204cd212080705038581c11361e9b04cd856ec2bb6164704dd821e4e2261f710bd28568ca226531d04f2831a43df209f905e88250c5cf54913baf19444ae2270af520095444e10020ba50bd2822b4f0261e290494824042b5a1df706229084c10ee5b1d294e82f14193277e3049b5084e174a0c35057a9004c8dc6093728509420c19720b36bc09dff8c15ea40132409cf6ace02760131b599510ac02763e305d25004ec2126908bff1c5e94b63a0bc525f19df8ed212080705038226c3d36167b0aed9262297c70ba51ed590f8cc7c7166529b150f8e6d6626070b69856acf63a56e2baf1c5e943c4a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89b0f4d828ec140e3fbaa023c7ffc3cae158d05b35be1e2db61d9b04235de1e11360807212259e1e3db615db0eed8226c3d361d9b06438281c60356387840082e94115a1fff0b3282d947d722e9b170e85fac10360c1b0b698774c2fa608f306a582eace36241691cc385a6415327971051691a1e950e15c105d488bfc3da94a878400822b42b020869065085c743da95c879ada90912d90f0c1126045321e16fa2ccaba43c5dd4ebf66f07215d9821caa0e0d5719379e7ec8612449cb043c5edc64de79fb21849768ade0f77072783c2bd4103d7707a15d9541c15ea15d6a383c281c45b2250cad83c28ec3c76093b044d87a6c13360807062385a1c3f0e21a91e7e87ff2aa0f0af52c835941e552615d5052a946eab20f0801045699fec2c520929069485c043f5a08772d7d8cbbca53a273d310382b742e7a1df713a18575410aa547b15e25881eddf62bc5065585b4c11660d0b0ee5820ac3c560d6b0bb887ffc2dea0a77042a85b3490820d0d0b6182cc41a9209490eba82f646d4567fb993798fec65de79fb218482b74c8b65afb377d58fee18ee5afb32fd917ece37643093afdc56acf98a0baab2fdc2b748bf77f1b0bcf5e7ee115a1fff19779cd94503e1f2d0b96897cc2da60d4b1df75bbeeedf67f450efb5dbee7c3e5bc52062876342dbd7afb848c897a2b5f70ba50bd28205419a624810bfe8311c2c8e089b0f4d828ec2d360a0735bd877dc12be594915e287a3c13563d4b1a3c897a47f76578504198253c6f760b2f0b678292c158a2c9505d75adeec2f60ba5043b8c9bc121e3d4b1a3c897a47f7657850fc78deec2f9e1f4f0562832bc124a68490f728a69c8611617b997794a74578a080105d2822b41356083305258d68c1252273d1ea58d1e44bd23fbb2bc282cdc6f760cb70f9b82b14592a16b6aa3dc29dc6b45647b84e9824aa88f70d4b0ba5961ee2da61dd30b5587ffc11ea53dab03dc5e943ffe0a2916f482b7413aa0d4b0ba585b4c3ba608f53c3056eee2f4a1db90bd29e6eca7770be50ff283054490225330b238791c3d361d9b0b4d916ee3bb66a84bcddcfa9c66f559bb8628829443ce149bb8ec69cc12e3777f4504af546ee100208ad0ac0835b486123aaeb75dc5ffccd762169049f55aee3b720af6b35dc85a42ffe0cf705778327c2f4a17ff04dc9a2eac5774b0105d250aee2ffe15b12b9d833dc15de0c9f05ef824fc95b617ff245d9a2ee64de0c8ea45dc3464174a4f3b047285ffcb78a08deaf9dc2e646db61d98a79dc5ffce0c608deab9dc85a4ebb66d3b219d94cecaa76171f0f4f9e76aa67708bd059f9e76a86770a450fb7827bc94b56d3b85db823dc2bee4a5aaa9dd64ec2b6e17770f7b9e16ab27717a506568568c95b67ddb3a1d9e76c13da1f0304418799c2cae09bf066985cf419461d870fc38226c13361f1b049d970ece0c60adeae1dc2e94170a098536845d0ee174a17a506568568c2dda09bd0ade85e9c172e08bf066985cf43ffa0c870b438226c3d361f1b0f1d90f6c170a09850b17892e4135d73db8b6994f6e176617eb1f5750f6ee0c61f5ebeedd376cf3b6326f04475376e64de168ebaedc55dc16de09df041f9e16af3b71f710ad19296c148a0b450ba287d142c4e0a170adb82edc10de0c6f05b7823bc95b617ef3e6d85cf485b54adb85d287ffc1aa6791b384d50b6e64de0a0ebe6dc2e9489b6475b3fad8283c3f0a7d1b33ad5136e2d6609b30b698774c176617eb0b558fae4dc4a096ebfadc2e948eb6495b3dad8573c170a675b9b598e3ca8eb759c504b75ed6e174a495b0ae782e1441e60a711b598d76c2ea266c905d9831cc4fe616d3041985b542c960a1b2a429106a92b70cad0f2188d2c12d2096f2a6287cbcacb63c1d19f182fb2acb717bb0fdd8226c15360a3b064d892e294b7785b0b14876dc3f6e15770fbb9316cb38a1676a62dd116cfa36791b322dd6f142ced445bbf8d859daf0b7177105d285e9413466c9b05c687e34109a0c4d0f5385a5c3cee161f048f87b7c14c63997065585aac2da61dd30569878ac2b5609b30ba590a6c9336281f147987e7c3f0a0c450587911ac2c7d499b8bd282b74512e43090587858fc19a60d5f0600832b4a98a4fbd369285abca0ca0b4111b5858643c3217ed1c0050a6e174a1fff06a99f0f2d9370ba52f0d825dc1ade1e1f0aef92c6c913608e530095226efe360b5eb84dc2e94115a09a333e987ffafe37080104569a46ca6361dd50aea8774c2caa1e550ae982eac7c5d4b1bbc8d9f46caa35531b8fd985aac10366e24be8dc2e943f0a3987398082b946355551ba28d9946eb78a0b5ea28dd671416bd791b85d2831149835691b86a585d2c2da61dd305d985fac2d566e24af0dc2004115a7a1b0f0a824542f5e0b1f26305e86e174a581b06738305c3b2e6c1b047287e14188a5bc5044b5b06ee0c60896a60dc2e943ffe0d5318d590c22883708ad060e89a4ab037177105d28268c3ffe78cb0b22879141a8a0a2704db87ebc2ede16f10af88218c2cc65d6b0b298354c11ca0ae505f794dac2e7a76eb056987b4c17a616d304e985f4c2d660d4b049582bac2c5616f50fff879bc908216cd2a629b4942b8576eb840083004195a1fff2ab5879bc2d9a08553e9285cbca0ca586b0674858643c320d4f23b5856041682169506a085b543e36159b06a58226c3b3616d30ec38781c10561e2b0ad582fb42dea7ac4a3b5c78c412220c71055085acc2da60c32a9b5c303c4bfe2317056e9ed0abad70ba532b587e14188a60dcaab5d3a1414dd656b8fff9e1ac14de2ae705d285e94f8d65a6b060782bd4d4d60add0bee88c5c17de0cb906698563cf4d70b7d2fa2569aec4d66a6b947987ffc16964c6b0ba5589ae15ba71cb27425f1ae3ffe1eb304d9931ae13a61dd30f9585aac7f95446b86699610af0d70c352435561ae2e5e08192832521ae3ffe53ab306e9feacf9563986bfd5d83743ffe47ab130385b4c2b56281f1f7d51eae15a61fd30b69820cc1a961fab284254eae2c464aab060785f74c456) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xba520db82394f36e0b5ea33bc30042f4a1db906b8826442d423e90a93bc30043ee217a50bb087d84f32e0a290f485d1de18021f710bd28314414a216510ec08779c3ed20a290efc8228c3ce17fb7868b82f3cc86e17a4a7dbc7ffc191a089719fd59edeb76e47b784469eede7856326eaddbc2e94836e08e526db9b6dc936e0cab0b69856accb6d6db7badb87eca9b6f081b3adbc774c175665b79cc385b7cf36f1fff06468f0acfe3549b78b6f87ffc191a3c2b3712506dec70e71b10ee987ecc3fe6160b062585aac1036091b0bff942dcb16e54b7055f8219c3f2e16ef054f85f7c1a7e252d0b5f552de2f4a1fff06699789cfdad58b78bd285ffc15ee0cd305fb542deddae5f370fff91a9cfdad5f378fb885e942b4617ff369b938dc168a17450637833bc2dde1def0bf7909143b720a292e9bcefac100d6d378fb88568c2ffe0a4d0b268347c3bbe17df051f878fc185e424504038790c3ba2089b0f7d82fd29c6f1fff3d1b8225c191a3c2b298d5e8de2ffe7c37059785f1c3c5e162f05e7834bcfc897c378bd285ffc886e0a9f0acf82e7cc86f0a292e2b510de195a15a3201b87c0c11061e6704df980de6f0a0aa2a01bc30043ee217a50bff9775c2ec21f610bd38219c1ace79972122828a4100e089b052d87a44bc8a6f48aeebc7ffccbae577137a49575e191a1f5eb2ebc5ffc3ffe49d73f6b9a75e191a08dea4ebc5e94145241d737739091283af5ed73f6bcf0ac7d5d5ed7af1387ffaddaf17ff0fff96b5c17ee0b9f0b5f9789c84cd5ad78bff8ced499ae1e2f0b178779c185e0ab705e7834bcf8ad4cd7bcf385e94195a15a335ab827942bca1de52d2b9835c19062304b06bc3004195a775727ab832a446094f578bff9895aeeaf0c010fb88790412820c5105289d55ad6af0c010fb88a7a4aaae1e4104a08314414a20b970b2b9d55eb3ce1e70aaabc5dc43ee20ba5065685ffc3ffe6d972f4b878243c926de70604827143dca5a57392b827b42bda0abf3e139099ab4af0cad0ad185ffcd12d72578bff9115cc4af51972e2b9f15ebc8a4266ae2bc3004195a1715044a82e043eda77b0a22bc3004174a0cad04d185ffc3ffe1f290454832a415ee64170f5b95914164a1f99045b87d8cba8e319b0ba68226c18ee0c870ec382bd43d4675470b015b65e2f4a17ff2b5d9265aab2f17a50bff876e41a7d79978bd285ffc3b720866a4cbc5ffc42d25197854f8d55ac32f17a50bff876e4157d5e978fb885e94195a15a3294b87c0c3cce1ea30ec396514113617c52ff854a5e18020cad324b85ca419521ec7047b87e04dbce5116b24bc32b42b4617ff304b9a25e137a15bd069f93d243ff96097860085e942ffe1fff388b828543f8a17c5258b8590410ce4267358bc3234194d4b17860087dc415121edb0aed8776c11361e9b0ecd8761c140e1e470f51892ec19f20af904209445ae22f7ee704bd5445e2f4a15a3360b87b6c13b61ddb044d82a6c3b361f5b0b3d8761c2eb61e47050a85a8c3d4608130b7c8208c13621e70b60bc7dc42f4a0a890be29ff9ac82f17a505589005c2f76089b0fad859ec3b0e65e70f385005e15621f04bff3c7dc42b460a890b6887be42b761dbb044d82a6c16b60c47046d82e1c3ce216a30f51826c41886206cb6f3c5e943f8a0c432ca287a8acbcf0a150b7c87a8af3cf1dd133a45679e3eb616db044d8766c100e0c470423892eafdcf1e9b0bc38fad2ddcf0c010fb88201c140e1e07044d87a6c3b361f5b0aed8566c1ae20b710b688274452315ce785d2831e43b0a0ac50b549799c15ba2d9b0b4c8774c3de609f305f98ba6c3fe6160b045585aac103616d304e9820cc2cca15ab0f458792c3ed608cb36938f0ac115a09a30fff9459ca8e20b2d0bc987d8c142617bd047c835b44d260c550f6a5459edc4e087d0fde8760c65d95e678bff9e99c3aee0d1f0bef87ffc9ad24266bd33c5ffcf8ce0a1705db831bc2dde74010bf75099e78565b50be33c5ffcc8ce1f97057b82a7c6aae16beb233c5e94195a67a70b7687bb4172e08bf06699c6c43ba657710fd985aac10366f4904468bbb2cf4f17a535539249c3d8e0ae70afb82fdc19a617a50fff98e1ce3621dd30fd987fcc2c160c4b0b558206c3b726d270ede9869c8d4e7486b0d3c7ffc2c060a870f4382a6c13360c7b0abd9ea9c8d4f0c8d0b3b5ea9e3ffe4e7113f55aa9e18020ba50bd2832b42e2a089505cf8334c8a4e638738d88774c3fe6160b0625876e414521ee50f129b49c3b7a1603054385a1c3d0e0a9b0f4d8266c18f609fb0bc3855ec142a1d8d0ad187a8c3e2616250f68899743be96d27925f880843f3209d92cd492ac28a4f17753c93c7ffc64de692786468287a924f1fff2e1385dd4c44e662719379789e191a16deb713c2e9413463aad05929031acc4f17a506699c89c3ffe326f2513c3234112d7227993782234bc8962278fff8c9bcf84f0c8d056f5709e2f4a0cad0ad191f1c3e0608830f338595c2eda0ce304df8334c19460b870bc382a6c3d3617070b43876e49a42177d0b0151f1e18021f710bd29f71c18a20957066999d1c111a70c8bee3c30043ee20ba50bd292b1c2ec21f610b048359c19a6638738d88774c18961ee50f1285e943b720a290f488596c1ab62533054d8766c18f60987363152b1e785621690bd298e1ce362326f0ee9822343fe6160b05148ef24bc8a52c110f18257c2c061dbd125f929a4404140c78fcc9af943ec55f4795e48e8aade8f25a92ba38288c2d4557479a8987dc2ce8f3c2b349051d1e3ffe098d1e158daccf6854b478b468237ae68f386d0ad154d1e3ffe098d3aa450d1e3ffe168d0b3b5751e2b460cbb06239c112ea8f0a830ede82c4aca8f28990b595151e115a17ff0b5a8e1e4196949479e09835b2e28f08ad04d187d0c19867e478fb185a0c1ad96e47850a85e942b460bf90f7c8250c47560878ad23c7ffc3eea095ea523c2e942ffe0c37062285afa848f09a30fff87cb44d32172ca623c24f42ffa1dfd05fe830f46cd5784792408311c2c8e) (ReplayFast.packedGroup 6 0x52ceb8afdae7cfcbd515f8f8782c3c78567e5fb4c79baec84be4e5f8fb885e942b460b450ba28589c142e1def050785b5c3b1a173d2da75097ec8be168f0ae387b9c2eae1d8d3f228d36ac8bf173d242f9817c2ece685f8ec699d3a90bf16370ec69763aa0bf7f4504635817efe8a1dd7224e92b3c88f63eb90b7a87fac103609d30ee9824acfb1d6b9f85d28765c11de15df0f8785cf4785671c33fa29a63c15ca449caacfc5e94115a09a3068c91a7c10da0b630ad382e9c132e1d9704778577c167e1db93e1787f5c785658cea34fc5dc4b13e080905228209c144e1fe7060b835bc3dde09ef3a4f9f0bcce09749f8bd2876e4f85e0ad71e159786ab13f4f1f05c685a9c152e09770f0f830fcfe3f7bb73dc78f0acc5894f1f84009547c13020cc70b6387d9c19ce15b70f3b85bdc3dee7d1f3e179ec12fa3f17a50edc9f0bc1aae3c2b28315547e7856611f06138205c10de0b6f0af79c47ef76e62c53dc75847eaa5e216923d795fbc18c27c1f0b3085d1c1a4e1ea70b338799c118e52773dc79cd94b002421fbbc38296af83f781f0f018299c18ae1e9f041f9e0bce6ca7b8ebc0fd2cbcd65e7b2f23979ee3c15a615d30b698774c19561fb3040d8e65c7d5d57ef840085dc4174a1fff357787a0417220bf10ba38215c18ae7c2f05b387e14d2c20a710572832e42d6609b30ad98279c2da61dd30be9856ac2d561f4b1cc387cb43baa094d064a9d594d99e758332b890912d5df62ef0b308349c2cce7bb6b177c22b413467faf3637859b412060d03058185c0c12c60c670f569f0bc174a0a370fc295dbc186a582f3e9082b74424e216d3da155dbe100217710fb882e942f4a1fff0b2f90abc15ba424504038281c11361e9b05ed8576c4e664aaf23a39ed0cb2060b6505698574c14b216d30ee985acc11e61ef3065587ecc14e2169904a887b0410d251410604879243b9a0a890496820943fc233fcb637d71f4100208ad34c79eedc3c2a0915068a82c542c3e0d010f80981ec3dad406fb05782e92ff5f0ba50f018299c3d3e083f34c7982bce3a147afa9d79b6bc3c060a67062b87a7cbb5d53af8b3085d1c1a4e16672ed7d6cbcf76d6daf8bb89bcbcb35e0bf1057a9d5942b627b2eacd7c22b413460af52a57859b41a060b0304b18319c2cbe7c2f05d2828dc3f0a42af056e92abcd8827b42a557c2e9415ca310f22108981a855f0ba52da882b9419be642532a392102a95f08013e1794b3ce15e0a810fa392a142e4d70afb4c787b5cf76d60afaca48cbbc15ca39873cfd5bcbe18c24b2f35979ecbcb65e472fbe1787d1af65f7c2f05b356cbea65e7b8eb597df0bcee094b2f8f6b910bc9591532f85698574c2da61dd3065587ecc1036399737a4554be18021f710bd28764418a20a5105a38245c2d2e0a570b2b876e4ac5e7b8f2d179cd94879d562f85d28225cb71e0ae5315d568be18c27b8f0bb39cd943b1a58012e43825c2f85f15b139a2570be8a8a083d21229db44100e32d33542510be3b1a7e44bc17d865ce3a1582f8572832e46d6640430f27540bed50a090eb017cf0acd31d402f8f6d8832c2bb55fcf9d00828ec2c761e3b17c08226c15361e9b0f8d8201c11761e5b168054f3ec39277890f9350f3e15ea1716bee7da5f410015dcf845685ffc3fda0d6d187e87f72cb9f0d590b2c8247418f959cf9f5c94c6ad39f0801045687854122a16d4b0e7c78842b0141cf8bff911ec15aa1fdd0635961ec14d556cf840085dc412c20b610bf88569cd3094acf84159f314145552cf85538325c3fbe0bd73bb29e76ad99f0ba50b7383184d2c20cb904f39e33e15ea7a6aac67c22b413460c6d0bb1823bc3e1e0c613b315fd3ef71e326eafa7c5984168e0c270b539a53c3e8d674f8fb882c242e12514eada7c28a44a1a0a1518e2878ec2f0e25e933c782e62ba9f0ccb0ee587f542cea1e750fbe858441406362b04c85a53eb60e25e92c2782e62a29f176712c296c1c3eb616db12f482e6411361d9b04038211ccf1d7a4f860087dc42f4a5b0712f482e64b09e17610fb0828a415220a5b0f2d8226c3d3608070bc399e3ab09f0c01238399e3c3b0e0847044d8766c3e361edb0b6d896a416e27e8f06b859e3e970a0caca3c7c2f2c4a3d7b8fbd2482002b71f531b31189fc6a971f16f53ec794e3e16be089732c78775afb1f458f0fff5763e2b4615e30ef18799c2cae25b4b2c7c25bc5dd9458f8b6682154da4a3f38b4c7c7ffc131a42bab8c7c5e942ffe1db904dc8323afd1f09a1140c57a3e17321d992747c25a4acc5768f844d87a6c13360c470b4387e1c65756a8f868c90c3cc51e53470b6b58a3e2ffe748f364794d1c186d6c8f8bd28334ca91d748fb2479523ea68e1e36b247de23ca68e17d6bc47da23ca68e1766b447c5ffc3ffe47b73ddb9fc3c968e0c36bf87dbc3c961e570eb787c7ffc2c6e168d056f55c3ec61e1fff04c683234118e09d73a2252c3ea68e0836b987c5aac10367ed6b187d4d1c16ad430f8600832b42b625ce72f0785ca419520ab705fb962dc3b1a0ba520db82394fc1e0add3cdb859dafc1f1dd132a45783e2f4a0cad0ad185ffccf6e740f04f68578c3bc61e670b2b82afc19a64c0f2ca49865c3cbe0af538e85303ef84e1ffeba07de03cf76e640f8bff9a75c3ffd780f8bd28334ce5ee17750fb882e942f4a15a33c939f7dcc3ee0b450fa28589c142e0cef0ae787634145241b7118287a14848a23ed0f975f7de3ee215a30526859343bbe0c2f1937822343ba21e433cf382fd4848a34dd0f7d587de3ffe1d8d377b9575c64dd6ef7993793edc3c7a424504038226c3eb61fdb0add9d1dcbc8972f790b495dc4f9ee0c6f3fdb5f3de3b1a17a526bb953dc145278f6aa7bc30bcf3ce0add373b5e3ded1ee4fb733a35a3de3c7a424504038301c140e1e07044d82a6c3d361d9b052d87d6c3fb615bb0bad8576c2b3652773a3b919dc13220d712ba3822443e2209b0a6bbc7dc42f4a15a305a285d142b9e0a29050a859ec12f6089b0f4d8201c2f0e42451f5a5b9de3b1a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8950bdb87c7c133eb5c146e082f3d4c82178ed6e0c7ebc123e30e8c6e0c574cf71e71b0dae0dee3c82d1d5c1970e9ee3b2b830c613017797062ffee6c10fd385e5c19ee0c9f054f9903d9381e9c18bd285ae4af09c9c18bffbfb04186e3c2b50e09c47c191de1c1e12082e9343832ad91b96abb041959fec1b0178f0acb8fddec18490a7b0611821580f760df73cd31daec18b1e82cf417d98ec18fff85b3410aa1f0ceb60dee3cc5765b8ef360c30042f4a0cad0669a09042c2a1715044a8249c164e1e17068b85edc3f5e0c6f048f8347c3e3e089f04cf8567c17021f6d1e15876e52e82e4c10b9e8783c9e0e1fff3493a8103c9834f076c6082235bc821d8d5f208275bb1830a1f0bd287ffc191a4acf223da8104d9fe1dd30695afd04de0a16f504eb828a55c01bf418b7a9f63bbe8315a30ec382e1c11360a9b0623827ec102608430afa65d07c4821e0f0b9ea85043b1a1fff52a0bb50465560a1f06469b3fc2d9a085525678774cba9e0d2b0b69832ac125a16f504a69210416867848f6a0c7ffc143e0c8d367f8774c2e960a2b0b7aab803ca8321bd0fff695062f4a15a30ef285f944b5259450f6d8776c2d461ea3044d8766c190e1e470b018d2ec1405a1418fff8275cd31e098d2e3f6f906fb9e7a1aef20c2b4c2ba616d30ee9832ac3f66081b1f5c9b894143d9641b9b29ee3c80dda6418bd28790c178a1dd10bfa87bec13f61dfb044d82a6c3b3616bb0f3d82e1c17765844f120c7ffcd24e711ee120c32e57301824186568568d63020aed045e826f42b7a0be30bf18769c2f4e159705cb85ddc3ede171f04ef85cfc11da0ae3402085cf4111e3c2b602087ffcaee20af5052f9575d40835b2f20377010618c2698ec020eae04111a9f810ec6820db3f0355970ffe8321c130e089b0ecd87c6c3db60d5b5dc09a63cfb9e6a8539b28297b770317750fff899ec3eea0a5ed5c0eb604106e55970ffe8321c130e089b0ecd87c6c3db60d5b0fff9aa1414be1f7537829a63b5b0355970ffe8321c2d0e089b0f4d87c6c3db61587066d85e1cde8df9818fba87e7b73030a593547766062f4a15b934a77a6061002174144c0726061a421e74c4c0c23041969f181a252821c363031fff66408223442d24a274f40706063ffe0c8d04c68775b7d031fff04c687b5b3d031f710ad187ffd35020c8905a285d143bde098d634085b5b4d030b250fb171a069cbe17a53a00828a4ba6e4244cd40c7ffcf84e1fff26b4830043ee217a50fffa72042ec21f6104c68231c14520a91210f9fd1339031fff064682634e889cc81aacf9b0fc42d20cad0ad187ffd8e021e030f818220c2bc61de305338799c18ae16570f7b827bc3d3e083f059f85a3c2e7a5cdf2d849f73c3b0e17870ae98226c3d361dd30f8d87b6c3cb6081b35428fae43cbe08f5188771c06100217710fffb54043b2217910428877c417e21747040b82a5c132e08570b739610c162e1f17047a85b3410aa0d0d0f15824ac2da609d3065587faca909d501e500bd004171a16a704d387a5c12ee0d6f0f0f8577c187e170f0b9e8f0ac2f4ada013ee785f5c3b1a0a2924dd82bd410be4acf223d85bd4a71eae018fff85b3410aa52bf298d8774c1a564841068682d0c3fa216a337c3835c3b40315d30ee98206cb39e0b5ee500c7ffc148a0c270adb821bc16de08ef0af7823d5180216d73ee78574c3ba6081b1f5c94c6c12dd8c018ad89397be80377ff0b9e9091479ea0a8f04e38583c181e1f0f0ae382c3c126e080705038781c11361e9b0ecd8296c2bb6159b1e159bffc2eae1d8d12d48c262dfff7dcf39b2940baefff1fff26ff92ffcc7fe0b47048b85a5c87fd4bff8fff82c3c11ea61feb1ffdfd14fbfd43ff847a94bfafbff6dff1e1594b3adbff3c2b30ff537fe115a09a30b36879b41a060b0306338295cfe8a0a3736209f73ac3ff5a3f2b6794bfc181e1f0f0ae387b9c126e7f450bab9f73ca65e7365048799e1cb85d52ffbc7f856c4d0be7f44be7fc574cb9ff1dd3367fc206cb39d4cff8b4a85d0415aa179d2ee798972f1ff08ad04d187ffca2fe0a27060b826dc2cc60ad727429f73c14de1e6f056987b4c17a608550b6685b4c13a617d306a5832ac1796092b0575858ac777616f5048683434126215c30bce8317415aa0a351a74545fe94fe4c7f06738765c2ece7dcf05698574c2da61dd3065587ecc10366c7f044b529fe2d8e0ba704639f73ce6ca532f29e7571fec58a7dceb63fcfae4dc494c7f84568268ca0fe0a6d055e85af43fae7dcf0f698274c8f1d507f840085dc4115a09a30fff93a14c58a4f3f0aeb8775c2d9a4acf223d821548cc616f5295f94c6c6f866cfd0ee9832ac1556359d0b19834ac2dd616d304e9921041a1a1dcb0b3982d0c12420ca305308790c2d2a1f41066b82b547da6179d0604834c412922c3d0ae154afe2ee20ba5045687ffc3ca63eb90bf587fac2da609d3065582f2c12560aeb1ddd921041a1a2b590698825242b86179d38fa53cfe10020ba5045687ffcfb9e1e29059487eb414ee16cd2567821542dea693f0f298fae43fd609d3049582bac90820d0d04988570ad27f531b367e8774c6b3a098b0695921041a1a0b430ed882ec419460a830f2187de4196d5a3f8400822b43c2a09150f1385ebc163e09ad0bd69073ad87f17a52fef8789c2c2e091704378787c2d3e1e9f0b0785cf42b727f451e159e76c3dad5fdf8bb885e94bbbe1d910ef882fc42e8e0817054b8315c2dce173d0adc8f0acfe8a4e853ab25777e174a08ad04d199b7c3cda0d0305818258c1ac60c67052b857bc187e0bad054785cf478567f45051b92df411ca7202b36fdf37c91be0a45060b835bc181e173d1e159fd14d31e0ad6be6fcf0acb8f95cdf86568568c3e0608830ef18799c2cae16370651876346f0948df90b49f57c171a15df0b8785cf47856698f0beb87634959e447b328d8fae43fd6081b04e98774c12564b8eb1afc5e542fc215b4beafc7ffceabe0b6f047a9c57aeabf515f0b9e8f0acd31e485f38af85a5cfe8a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc010fb885e9467c6f911163a828ec2c761e3b044d82a6c3d361f1b0f6d85aec188e1dbb04bd9e11c4b521dd10b3882ac42d620a8906a085f143cd26e46d9c8c30043b320b9941c8858643cd22800c1c8d7a3c1959fd918bff8237b7b231fff0f4687ffc19eabf1138c7b2645ae22b9911874a564617661fb30b698774c3dd60bab4cc86e646550623134cc8d0c24164671470b917264618021f710bd285ffc11be0adf0687828a50d222a8311898af1486120cab059185c8c2da60b4305419e8d42fd61fcf5cf087745b9220aaec348c30043ee230e905d987ecd362216d30ee982abc3dd60bab21849ca24164617230fe782d0c15061dd16e48e1244d212f9114188828ec2c760ab10b588226c15361f1b0f6d876ed81218491860087dc4100e0a070f038226c3d361d9b0fad856ec2bb6159b0b3882ac42d62c0918544835043cd22712df88c2e957c229640cf88c330dde230d6d04d187d0ce28e1f6305deb9503ae2317eb050d85b4c10660cab06398c3a46f85bb118fff833d532219b1185d987ecc18e616d30ee9820cc3dd60bab050d90c242e46b9e1059160c4618021f710bd28cf8c58ea16710b6882745f2220a3b044d87c6c3db60d41054485864154a201afc88c32b44bd24e8f05cc66447122230e93cfd8aa0c86118911845682ecc3f6616d30ee98352c2ba60bab1d2190c24e319be118672b2c83bc231e2164c0678463d1a08f5388f6b84610020ba5045687ffc3b921f65187482ecc3f660c730b698774c1066164b06a585cac19561eeb0ae982eac14364309059185c8cca0e5a4906b68597415aa08c104ca670463eb65521066d6b0471b828b210ee99cc3be8231eeb2c3d857aba82379bb190d89704100e1e07044d8766c14b66608ec08c2004115a1fff0f0a824542c3e0b1f0ecf87fbc2fba1e8d13a182b5380231fff0fba829bbffc30ba577f08203c2f0a1e8ef7f0c2e94108a1d85059763f862ffee5c10b5f6df87cd8208beebf0f9b041acd97e1f360826fbcfc3647b0ed569f863ba20b70e3f0c260c3d06fbe184568268c19861f431d4d7af863ffe7bb7047a9ee3c2ba65cff0b3b74f86174a166505b2b5704c70dc3e185d287ffd0bc2165306a9ab78419eaeee0d6f0c5ffc3ffeb1e1067aa59043c2e0a970acb85e5caa3e1e56c2f0c7ffc3eea99e0dcf0c22b501c209a2ccf0e2785fdc2a9e1f770ac7852c8189e18bffa47842f2db1e18bffafd843f4d91e1f770bfb85cd82bf610f2ba5903fdc30ba5042285f744e86cee0f770c2b1c11ce9640e770c20042ee2a2e10f3082d84114e08ad1de1acb842e460b2306619c51c1ada17eb054a858742da60acb055a6cb8613461fff0f758fb0c2bd5a2e1840085dc52c821791042887c5c115a1fff1de1a638419860d6d054a82b54181a172d065585aac2da61dd30bf59c51cd29198e184d187ffc16461eeb0af585b4c3ba61e2b0bf585aac161a32c30f9660386158608c33f236fd87cd820966efb0cf0ad9ec19f61a12382c8bdec30a33241a858cb9ec35685045363d86174a1fff0b11af6859742d56166b0b6d84158e1f4705e4b9b03b6c30ba50fffb4d85cd820bc9046385d9c13ae7304e9b0c3004174a0cad0fff85ca43e5208e704fb82d5c13320bc94ae0834db9ac315a3051d878eced1e093aeab0c56c5f2c195618ad185a1c2c8e0a031edd8580bf2c30c0154b08310414821641282f6a58618020cad0ad1bf1842c5217290f9482b1c11ce1db70fdb855dc3eee09f70676859dd94c20d3704cc828ec3c76093b044d87a6c13361587062385a1c3f0e7347050185a8c10a60a22e530c2e958f82d2610572b0983a4c31fff047a96e3d37826cfee130cf0acf9fed6c0fe30c3004174a1fff7360857242dca1f650672b518412827ac8ea30c3004195a1fff3982858542e2a089504938785c2f6e1faf048f87c7c133e0b810fb6ab704176617b30fd9a2c842da609d30ee98783c1a960cab0659824ac14560a1f0b7a823d43ffeeba1061a8caac2d9a48410f1682d0c129a7848f5d0e5a84103daba1c5908302397430ba50fffbf685cd82c18105e4b7484f5927305419094913fb4346a70fff6f6862eeaaca160c082e943ffecaa1736085724179216e50fb2833943fae1767051b87b5c1aae0ad705eb8275c16ce1f47057a8c3a42bae0bb30bd987ecc2da609d30ee987bcc1a960cab0659824ac2ba60a2b05d5a2f042dea63854b50c20043ffe16cd042a9f63c90821e2d06868ad6412421ec3059872a86174a1fff0b1482b1c11ce1db70fdb855dc3eee09f705ab82bd417926d3b3782831db594315b105d287ffdd842e6c10ae485b943eca0ce54e90b82843b220b4706738305c122e16970ecb8225c61d20c8d0fd9a6f04abe1e0a1c190b1c85678233fb0b0a8785c2f6e1f1f04cfa2c855b81cf218f16832ac64feb7218b6982b4cf71d972184d182d8c2ec630e8e390c59842e8e16c705138349c3d4e0ba70b33b2c8661d28b2185d987ecc2da61dd30f798352c2ba60bab45e060c863ffedd21358b9f0bbba4369270fff674863ffec6214b10bd8853242c5217c90b9484d24ed980f290c7ffc191a0d0ee290c30042c82cbc0fc90ea4843c2ed9810b7366486124e5f4f04e36a4872242d9810fd78247c3e3e812156e064486181e0b0f0f878c3a502430bb30bd987ecc2da609d30ee9832ac12560a2b5d107d8862cce099f6cc082a3b2c4316150693b66042c1dc621860082504a29e1ee6dd10c5bd5d442d9811a6d7a88618020cad0fff85c54112a0a1f057a8207c908216cd05a1878b42d46094d15ac87a4dbe81ec218600832b43ffe16290b9487ca4158e1ec7047382b9c3b6e1fb70abb87ddc13ee16770646a5f041a6e0999051d824ec1136099b0f6d82b6c3f0e25a90b5182d0d9f8230e95be0991ec2f65cfc1b67f8774c1a56b7c186b887f451d8197c1e3e0a810415ea0c76e3e0c2e943eca30e975e087ecd3783306b3dc77af06174a0ce530f872f06f49e15c6c5e0dee3c785636fed9e0c249cf85dd3c18600832b42e2a) (ReplayFast.packedGroup 6 0x9209065f82afc2f2e1f97057782f7c2fbe0d3f061ba80c42c468c08c904c9ca5b811e2099bee880f4737a4047056b828ddf5a1dc098fffb9b04bc4dec09f3608795b581327fd40b8730264ffac808c604c5ffc197e1fa7043387e5c19ee0af7057785bbc193e0a9f0befbc343301317ff4dd87a02610020921059872026174ab0090422a7fc3601317ff4004a05c43f6e0c9f6004f9b043b3d80098bff858a419eee6c10efb67fc6174a17a50bff85e142b0a8bf140b8858a42d8e0ce70adb85edc12ee1777067b87bdc1aae0937065bb37c42d6d8bf18bd285ffc2c2a0d27048b87edc10de1e1f0b8f8327c3d3e1ed70b07822bc3b9ecdf18adc8a7a538a1f5f18400822b42ffe16ab0ee9857cc2e9615eb34e7a05c42c521e29049482ca4198e16c70673856dc2f6e09770bbb833dc2dee1ef7048085c043f5a9ef1853b8df0dae228551367f832ac15561dd30b698274c3e660ab304c582e2c14560d2b05d98772c1ad616734578c2e942f4a16f559b88355dd9e208450bc285614126e0cb70b5ba73c62b72a0b0f678c5e9442d2ef71049b82984145284f1065ba82c4908216c30b5b613c6174aaf71587882594158a7487059b8ef24be8e0add13916c3c62ee209a30fff875e416f21f510f41823c43ec60b310f668bf0bdee317dd4bb86bdc6174a09a30b618348c3c0a1e83534065dc62ee20ba50bff87ffc16461f190fa185b0c11720afd0b66821541a1a25d90eba6cdc6174a17a50ad883115fae21db941b8c3184f3b5fd718bb882e942f4a09a30fff824dc2b7279db242085b3410aa1f430b61834343ec616b70518876c41a9a0c090ee296d143af20b376068832db62e31f5b056d8226c13360807049dbe44302e308010bb8bd9c411021ff105638319d63c2dd3104537d9c6174a87b14fd8b7ec4108a17dd6d3887f9c3dded6310f37769c610020ba504568268c3ffe8071048185c0c12c608570f5682eb447e62deb0f75827ac2bd61deb05f585b4c13a61dd30be9820cc15a61733067987a2c2d561f4b0ed99ee3c3e5a38f30eea85754169a16950ac087d44194276c1064c8259419723896c038e6784192eae311ccb77ec72f62cfb0cfd8c76dc2aee09f7777073ec62ffe0cbf0bcb82bbc17bea9e0cbd8e9b458da2e6c105f7a8d430f6317ff6958b2ec5a7629bb18edb82bbdcd820beee5d8c30042ffe0a416bf08219ba76317a50bffbe6c411ce0bb70abb875dc11ee0af704fb857dc17ee0d372c5b9cd942e7a15b947b08763416ae7dcf262d616c7cd820b9efcd8c5ffd83620cbf055f85e5c3f2e16ef05ef85f7c1a7e16bf39b2b00c5dd820c36e0d8e9b45cd82c6d10f2ba6b44e6cad711367f8df0c73861dd3065582aac14560d2b0b698274c17661dcb0b65afd041002177104568268c3ffe16cd042aa8f43a56308010bb885e942ffe1623539887644172217910428877c417e2174704738205c3c2e0a970acb85e5c10ae0c570b73856e43e2e0ba51ce1acb84778643096b98bbcc42f0a15850af382f9d416317a54e28a8144182a1de50bf28ae0cd211ef318fffa63842e46a3317b98dc51c4d5a172ceb98c2e9416ce0c4578c069cc7bc62edd14c98b74c3f66308ad14c1835b474861f4b0be9877ac2e460b2304c185b0c139e9c510b9768cc6115a0cc30606835b4152a0ad4ee98c22b43ffe16cd042a85cb4195616ab0b698774c10561e2b0ad585d2c86120ad5054a85bd4928d9931840085dc41346178d06268e65c84ca0cab055585b4c13a60ad30b6595a15d30261ceef18c337c3cde0d5f54686b8c6195616d30569856acf71e35a2eb18c7ffc2d9a172d0655adc84c909863185d2822b4134617ff0fffae74584620abd0b5e824fc2ebe86d106a982a3544631f7526c1708c6174a1fff44188354d3062e6c1636885b7c7d72ddd12d2385fac103616d30ee98352c145684318fff85b3410aa16f5295f660c62ffe0cbf055f834fd406188318bffa00c4197e0abf069fa5545406316bf6018c76351fc18031840085dc4115a09a30fffa77458da2e6c10b6f9691dbba2531b1be19cd947386d71151a88774c19560aab0515834ac2da609d305d98772c2d9616cd042aafd0547a316f504868343412424cff0ac077746191a1ffecee8e5545dba308ad04d187ffc1a060b03066f89ff4151a16cd0b96832ac2da61e2b24206e7462ee20ba504d185ffc3ffe178d0fc6831343dbe0bdf0f7887e8c1abea6d105468588c1aa60d2d05558274c3c6616cb0f3587ffc3eea454704f0ba6049ac9a6d1f360858fb8da3e6c10f5f61b47cd821f3efd68c2e943ffe0d53546866b47d9a217ff046fb2b4616beb2d0c568d631455b26908d968dc63c12de1f5f0b6f85e9419a60d0f0b9e82b7d1ec21d8d0eeb7b346174a1fff05e4a934319a31d770befad347cd821e3eea68c5e95cd8215b90f47693462ffe1677046fb9b042dbdb8d18fff9919419ea6f052c0d6a3462c46ed510653b4343e1a3955125236c3479ea29d50e868c287c2cee0b5f67a8add4381a317a54ba8831a4178a690965a88201c447a1e98e7a8c7ffc19ea83515d886dd4612dec3510eeb65d4767220a3b0b1d8226c15361f1b0f6d876ecf08e273345a892fd396a3081915a062d462f4a0c6905e297f3c79161d7d12a568d461a32c3e0e1a8c225d2aa1835185d287ffc179273653ee7675472aa20836f6a8c59dc143e2a8505af8225c4c8a096f4aa8f19443ebe1fff0546aa5430aa30a330b1985b4c3ba60bb3187494c6b52a31fff067ab5c459ca2b15185d2835943eca30e905d987ecc2da61dd30f758586c1756e251218482c8b9ca30ba5298d8df0c5506b9910ee982aac3ccaa850e328c2e943ffebd910fb287994108a17850ac2833d43d1a2a8338c7a8945f0a2fd90f128e7c441159a251c228be14415be29e90fe782abd38a31dd166289a42540a1cc518fb885e942b4608070503a124411361e9b04a18e04b08a30d0f7c28f5c44a63637c30ee982aad50a30a2b06958274c3c36b0518b7ab4146115a3c1377889210340a3)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa2690b1485ca43e520ca90f638239c15ce0bb70fdb855dc3aee1f817134aa5a415eac968d4b4faf841a6dc96985d28568c2b320a3b0f1d8226c3d361f9b0f6d85eec188e1e5b0b43892042c060a034ab082df42afa1737040987a4c13fa0a53045b87ce44e6609911f48832442d0a1e490f5b8c414124a1ee5124d9cf6c3f15e269c0b8831db44d3d4690b0a8785c2f6e091f04569d7ec88f6f411218485c8c16468449050f751a618021f71643485d843ec21f09044485d1d05520af530e49ffc47af5c869860087dc58f521d910628829441612170906738245c2d2effc90bb3abea5df5381710b8b6bea615ea70890fad8336c11361e9b04038311c2d0e233ce3d4eaea4102e15b7043782dbde352eba9e6548283b5753a3a905c682a5c12ee1e1f71d4bc6a42e1de3a9868ca30a3475385a95ed4a66a41a32c1a8ded4c2004115ac5a952d4878a412520b290fb3824042e021fad5b54bde234b53b6a954d4716a61a32b1a8c2d4c79dc2c3eb6a940b887e7b3353160f5b54b60435353a1a940b88243de3538b893fa76c6a61002eec90b40a9aa543538171058b706a62c2e161f46147faa610020a810b3082d1c158e0c27049385a9d9552b6a9e74485e93ad531dbd05be8936c3b8da6a98bff87644102e0a970acb85e5c18aeee88f554c2e942f0a2edce554c20041902c2a8f954c7ffc2b1a0a8d15ee8b6f43faee208e154e05c42e4d82a98b3085b1c144e0d270f5382e9de1521f26e654c7dc4174a15a30fffa30a4168a17450fa2856dc10de08ef0af7824243dc6810906a9ac2a42cdef0a9ff04a05c361531fff705482a3412dde0a98bd282bd52a521f1b064d8566c11360a9b0ecd87d6c14760c870bad8221c3c0e69094e94bff242dae313b05cc87664182a93290656ace4412d21dd105f6859c4f5f609b0c994c32b42b9ebd290f97820643c32f528de94e6c453312e588ce94c2e942f0a15850ae7ace443e5df52985f6857f43cfa0802ca94fff242dae9a290bd2828a47226a9293afdbd0448612ce28d494c3004174a17850ac28573c3e5e5f3b2b2d878ec3d361e5b04c8856442fc20d410f5085a843e09ce29845685c8c16460a836d14835b4130615cf2f9d877442c7639050afc768a61986096ecd14c30042f4a6909069e8201c11360a5b0fad87f6c14760a2904c885644182217e106a087a842d421e991a86859c318531f7105d28568c3ffeeec905268793412ee1e1f0aef830fc1a12b4d106a9b7b257f9269095be48201c3c0e089b0ecd823ec2b360af546e47ff273f920ba4dfe4c2e95df929fc98622a6e23df9317d75be482bd5af918fc9bafd90c256b11b7c9c3d88217baf9317a50656a77243e360c9b0acd8c4ec11360a9b0ecd8305414b60a3b047d8216c3c0e0b990eccbf72417da7afb050c8d513fb930cad0f3e8267413699dc9d4e4858ec15360cfb46e4c2004180275fb3162911ec8612b58931af835042c421581046082b5410aa0b5ed4e4c5e9417321d993afdbd04486120a291c8997cec6f760c2f0f57a2624dfe1dec98fff82a3416bdeec98400822b532921e15048a8345412da0b1f0b4f834043e0209ad0bd6b0025b59382c90ad882e943ffe162306a987a352592ee890ff764b26186a3b690b69bc124a7b582c985d287ffd7d021ed7774487fbc839e447b0b118354c188a0ad515e282b7419560aab04d585b4c13a6083305d98222c3b9617eb0f19833cc3d1616cb0f358292c174a874912408311c2c8e9149044d87a6c2e9e0a3b0b4d8281cf08e34790ee782e3c158a7955222461d262ee20ba504d185ffc3ffe5b1d052c900bc2f5227332fe7a5e242e9e1dcf42a4ad5243dca8d491dec8773414fa0a13060482d4411f18d498b3a857643ce9b54985d285ffc3d8a16c5053e827841569854985d28e9f4124a17b93705665273c92088d58a4a2b453b12162332326c5263ffed489436864526188e1647044d87a6c1476169b0503ba703bc93de11040067926174a08ad04d187ffddd1286490f368798d8da2165f0b118354d4e61864985d285e943ffed1896824856c41452a24906a9b9b0412be4acf223da10c42dbda249f5c482e942c46984940b89d7ec88f6f4112184a51242f0a15850be7a7144195d9449845685c8c1646179f4224c21547cb60ad5068ebef8330930801048085c0410ee2bc57824fbd8414c2f5f0e824c2004174a08ad0fffa76242c460d537dc4878a412520b29048085c043f5af789843b94a7446269ef0cbc4c31a417322e0b051d8226d16a1fb89c0b88575cc58aeec0cdc4e2e25dd81eb89c004b9b058362095ec5c4c2b4c2ba61fd30b698774c10660cab0f758206c3f5643096cc477626e2264e84cec4e0025cd821ebf3232878dcb8fe573adac4dd7ecc58a447b328379626dfe27109218489c0c17561dd33a62766273ec21722ccc4c7bacc8c215ead4c4c2c8d8fc21722c4c4c2e942f0a15850f6774626174a08ad04d187ffc157a16bd43688354c3d1a6d82cf44c56e5dd1317a53889b3a26a7764e84c744c302c2ed61eeb125f8816b2d130b7d06088d6ab4d130ba50bd2832b42b460cb9045c8593c159e78cf6544c2df418224c090f7e827f45466089d0f6c83094dd618289addd9311da821bc898fffbd2252e4217b304e982f2c3eea251efa44c7ffd2912d489854685d7b2913175f511887ffb49130ba50bffae4242b620c4504c282e143f0a80094c04b42242aeea6d105ef742262ffef7090b5f85fbc17ee1e570f5f8259c3b3e08bf04ab878fc137ed4d15c687dc262ffe1fff4d84832fc3f4e1797064fa93442d1a0cf541a89a63b36130c010bd2832b42b46e6c10b9487ca419520bb70ebb823dc2bee1eb7055b834dc2b72173d04cc828ec2c76089b054d85eec188e1dbb42848204c2d4a7944c284c5e943f8a7770dc84f3025fb4217ff5f04b1824148a0c27040b856dc10de0b6f0b77857bdfc128109f36085fbbfc13e6090fff6f8262ffe1fff0b3085d1c2d8e0a27069387a9c10ce16676bf0b98262c460a8d76a8718262ffe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17e30acb82e5c2eee1f6f0b8f8277c2e7e08372bb88c3a42eea0bb30fd985b4c3ba608f30f798352c2ba60bab6f6c8223c2e7a7f44d19cc7dc42f4a15a3469c82d142e8a0a17063785b5c3b72c680c69cf04e55272a539449c87f5c15ae8e38d29cf64e51c720ba70f8f9f0bc3fadd939851387ebcf85e0ad6d49cc305c3b2e8e38c49ce44e51c721d970f8fa84e322730c170fd7a84e72fb27f44e09cc5e943b2217470f0b82d9cf85e1d8d0edca5f651ec18e398bd2ac8e42c2a0d1704ebab7043b1a1db905d987ecd1ec216d30ee985cf43de615d305d5b4f043c1db239d21cbd0e43b1a17a50edca3d84848a0807044d87d6d9872832163909f0bb98730c012cdd87dc3e8730a370f6b8355c17aec181696c690e63ffe718f6bec828dc2ece08c70f6b82f5c2eae30e90b9e93a14176617b30fd9a3d842bae16d304e98774c111a08f565688352c19560cb30495828ac2dea96a0ebecfef652fb33cf5212285cf43b1a15c7156c7ef663b1a8f60ddecc2e942f4a1fff05c68269c152e1e9704bb875dc1ade1e1f068f8577c3bbe0c3f051fad3442fae3c2b0ae485b943eca0ce5187482ecc2f661fb30edc85b4c13a61dd3047987bcc1a960cab0659824ac2ba60a2b05d585bd5bdb2170f0b9e926ec15ea085f6568afb66191a96a0ef6cc2004115a7b8f46e08e61d6b820a99234385a63adb317ff5bf0834fbcdb3ee89600869b663ffeee897cc061b667856cf210fff6eb662d8e0d270b3387c9c15eae8d8e56cc30d549118ad98fff823d549b1b2d9861ab4363a5b3aba10bb864b66115a0cad0f75827ac2da609d30ee5856ac1416d6a9060187df416ba2e6121c28a8cba9b3d6990f4765366158eb1e0f26ccf0adf8b1a4d98bff8589c142e0bb70637833bdd75216eef46cc30042c8217a755ac87c9be1b317a54f448271ba1b308017fac826042d8e0ce704bbb9a63feb308010456b6d642c2a1e15048a8349c122ec7590fff823d488f60ad5056eaaea38eb30ba504228583c78568c28edacead64164e0d1f6f2c6ad66174a95590422b0d6546b209a70f4b8f0ad9951a3599e15abfa386b315c70f738f6ac2e1e1fff047ab07a3dab316471ad48311c3c8e089b0ecd8296c8b7595598fb88568d02b20a4d0f268269c3d2e0ba50bd2b05642e1ecb990beb828a5c2b20a4f065ca7fa3c2b30c111c659321b82b3a5190fff605677cb2c819562c6f96734321ffeef2cc2e942ffeac5904138305c136e1db70fd787dbc15de09ef4c048588db8b2bc59061abba256d52828906078211478560ba50bd28faac1972158f7e2c82b5c1452e118fe2cc56c506e1bc59d604829bbb8b31775057aa05c414ddac59865685ffd60b20aed0b7687bb43b4e0b970bbb834fd6fc21623542c85dd415ea8171052f6a16710b2b0d1052f621663ffe0c35540c6c166180217ff4bcc8790412820b47067387e5c2caeb7997bcc8588d1f323c2b7af463e6758121716fbccf9b0412adb7998bba82bd5df519799840085dc5f732096105b0b7d83f73317ff6ecc82afc19ee0af745ccb0e6397333c2b4dc462e662ffe08df0fff823d4ebf6447b3162b3463873317ff0b5fb00c5fd820c36eeccc32b5cd3280097accb56643bda85b0faccc32b42bda97e0eacce0665cd82d6990f4785e943ffe175551a88257c15eab6a950cc828a47792811904a7b8704f71e08f53162686663c6e3c2b41b86066617eea9692c5b85cf42cee8f610ec682d5c7856eec1183594c6bad33e3a977449691bcd33080105d2822b42c46cf190b14878a412520b290bdb87bdc120217010ad687eb5d9320c45042285e142b0a0d57049b832dd416216b6f64cc7ffc11eaf411223d92b3dbad20add053b87ffc2d9a531b042aa15448cc6172d0ee982b5419560aab0f9982acc2be6098b05c58252c1a5616d304e9826543b960d6b0bf5859cc186a8af0e78cc3004195ad2197e8c85ca43e5215f754b4b6c643ffe08f55c0cb89a3b6330ba50bd2831142f0a1e9905ab859dc156e093b05148774413360adb5a0c859c3fa33f5191e159d7ecc58a0a1f348db34671f924309560c7d4663ffef119628cab0243cbea519847ab8ea38a33f919774461467d4320b22fc8cc7ffc11ea447b47e49d7ecc58a4309560c82b7be2331fff790c830d50c32a818f08cc2df502321dfd3643604661822292b065682df51c320c0305ca82d7454658e1986088564414b6165b044d82a6c2ef60cfb4b4461866174a1fff0b4782115343308f578d47a8663dd616d30415878ac41cdf219ee0c9fc7c121dd2198bba82bd502e2e2690f2f8207dc7525daf0487770663ffe0c35067aa05c3583308016a0c821541242cee8da0cc7f45a8331fff047a92b3c2d9a0855298d85bd5d5d1b8198fff823d4ebf643094c746a06611eaafe8e40cc30043ee217ff0520859042ec21f610f84822242f4e08670f33a9fa42b8d9fe985d2821155821afe9860087dc577d217610fb085e9cf32ec7e953f4dffc4a79dc7e985d28571c108af1a8ddf4fd7a4ab2eabe97fe4820db57d308010bd287ffc14526401056e87d7cd9fe691b3f8d8774c959e62c50b66821541a5616f5056ab7b041a19f5e9860087dc4174a17a5697483114108a17850ac2b2ba583d20c51052887b9c3bce17e70adc942243eb6b171044d8201cd211c1e9b8c7b8ea51dd2ffe0df74c20043ffe16cd042ab79259dd39ec1056a63ba62f4a1fff0ee892b3c2dea9c110514859c43fa20d0f367f85b3410aaeae98ee9834ac1a19cae98bd285d9c452615b9461474ba7d9d217a50edca89a415ba75fb4cc485c8c1646d4e9044b7b3a62f4a1db95134b8ea415ba62c57274753a63ffe16cd7b98793a6fe9e447b7a0885c8c16460d0f4224822b331d30c010fb882e942f4a0cad0b9487ca411520ca90f6382b9d52d2ffc905ab87a6414761e3b049d8226c3d36099b0f6d85eec188e1e5b04bd82b6c4b522481057a826446b724249054485cdc199216c904489f0c4802e0a15045b87adc198a1f39342487744156ddd698600832b5fd52) (ReplayFast.packedGroup 6 0x1fff657c8354d2b2199c5840085dc42f4a1fff5d02a0315090a096105b08769c2c020b010baa876e5518a08a767628271ddd12acc4e762c3464174a1fff657c8588c1aa6ba057662830d415ea58095b548ef24785616cd042ab831525b285190ee582f2c2e4616d304e98592c2e560cab1db487facb4920994f662c7ffd598b1727067aa0d14174a1fff657c8354dc18a1dcb05e585b4c13a6161b0615876ac3fd6b050d462f2be486123c2b0ed58274c179608a77062c7ffc2d9a08550f3a60316100217710bd2b2be5740a0b910bc887e4410a215970baa876e5b68aee89058b87c5d268ae34573f090c23b68bcaf95d0285b9c2fbab345057a8ef25ca89b345858b87c5d268b834571a2c7ffc2d9a0855068660d16174a1fff657c8354c3c56092b0b698274c3dd6161b0ed587fadc4a20b22f2a2ee814785646b12742a591413ceed590f8b82e94134615a30fffb2be41aa6b7f90b66821542bce0d0d3444878ac125608130b698274c3d260cab0f7587fac3ec675710f166591795f216235d02a04638c8b0ba50bd285ffc3ffecaf906a9b0015448a166105a38309c2d4e1da70fd3876e52f31a2458bffb5e15588a1ec705db875dc15eebd8557c26b117a88a0ba50fffb2be41aa68b98ea22c568d5bf284450bf185e9d10098445c942b0115d08a0a0f59428243bd08b1f7105d285e943ffecaf90b118354c2b72df850f84aeb63808b0ba50fffb2be41aa6dc18efc2e2b6530099f85fe428575bdf0b718f4c026be162ffe1ec705db875dd170a0af6ebc2c2e942b4617ff0fffb2be41aa609e30af18778c3cce1657055f885a52f318b858bd287ffd95f20b570ac6876e4174a1fff657c8354d58b1bd85f2c2b761615ce08f705d285e943ffecaf906a9876e5f7320a8d0b3b796162b468c8564c28278cc32e0ba50fffb2be41aa6b9057dcc72616174a1fff657c8354ded0aa185777c8297b430b1fff657c830d43d1a0af505d287ffd95f2162306a9ae8155031f68585d285e943ffecaf906a9ae815650a8a856d42856e54009da8585d287ffd95f20d530f46bee63150b1fff4f08b2be3650b17a50edcbf213250b0ba50fffb2be41aa61e8d5f2c7f216174a1fff657c8588c1aa61e8d057aacb63190b17a50edc82e943ffecaf906a9b7964151a0896c242c30043ee20ba50bd287ffc13920bc906b287d9419ca30e905d985ecc3f660c730b698274c3ba60833047987bcc1a96161b04958574c14560bab050d85bd5da0a1e41062882944172e16570bb3876e59cf20ba50fffb2be41aa6ba050f73859c43eb6089b04039a4255f5217175468bf825a0a1ed05ca8282e943ffecaf906a987a352b221f5eca82c2e943ffecaf906a9b64151c0a0adedc82c2a3415bdd905e73c82e943ffecaf90b118354d740a718f5f0285d5c16aeee890aebbcaa562a2d0d0df02c2e943ffecaf906a9bd8142cee8e058546a5643ec0bcaf9139482e943ffecaf906a9ae8152aa208f557086e816174a17ff0fffb2be41aa61615049382c9c3c2e17b70fd7831bc123e0d1f0f8f8227c153e099f4a0287d955b820c7304198286c3d1a9591050f650162f4a1db905d287ffd95f20d53582c82a34143d980585d287ffd95f20d536f2c62016174a17a50fffb2be41aa61db96f2c680172aa2090ee002c20042ee217910428aefe478561f1705d287ffd95f20d53219e6dfe6174a1fff657c8354d531216a904f58bdf5d551bbf98fff87a3595f19bf98bd287ffd95f215b90f4682e943ffecaf906a9b16a5dd1227fd058b60fe6189e0cb937a26f7e6174a1fff657c8354c7165adf985d28568c171a1fe30b538269c152e1e9704bb875dc1ade1e1f068f8577c3bbe0c3f051fb7be43eca30e90639820cc14360ba50fffb2be41aa61e8d4ac882d7bbdf317a50edcabbe3ddf3fe0956046bbe6174a1fff657c8588c1aa61e8d7d7cb8ea42eea0cf5596c8217bf5f30ba50fffb2be41aa6170f0422af96395f30ba50bff87ffdf6f215b105e4a6025976280094a6ca33442ffea8f96a7c832fc2f2e0c9f05ef824fdeef21ffeea7cfd66589f208e704fba570389f3d6d97604b1b45cd8217a50edc99195c9b1a8f98bffac3e501f2f7990fcb6c3e611ce1fb70abb87ddc13ee43477f60603e62ffe1fff6b6cadde4197e1797064f82f7c127ef77984c6bfb036ef3e6c17accbb0254da281096a6882e7da9b1fb798bd285ffd3af2166105a382b1c184e09270b538769c3f4e0a670fa38259c19a6b3c10ec69c63d2fb29920cebcc5ffdacf20cbf055f8219c2f2e1f97067b82bdc15de16ef064f82a7c17be17df049f834fc2d7e0c370ec6b00c4174a1f6506728c3a417661fb30b698774c11e61ef306a58574c1756b679673cc7ffd1782162d6f6c6d9e663ea372ceb3cc2e942f4a1fff0baab2ae417de09bf0f1f858fc3d7e1e570f9f822fc3b3e17ef05cf8255c17ee0d670efb878ddff721653040a8305540f215c90fb28339461d2611105d985ecc3f661775057a85b4c13a61dd304af823cc3de60d4b0655832cc125615d3051582eac2dbeded959dc681e7a9b2c1b9057a98443ff7317a569dc87a3c2b72d69905d287ffc2b9216e5187482ecc2f661fb36ec485b4c13a61dd304af9691c1a960cab0659824ac145616df59dcc5bd57db1d3b985d285e943ffe0d190edc828a5737215c90ee487d9419ca30e9696c82ecc3f66162d0b698774c11e61ef306a58574c1756ded8dcdcc2e956d7291b90472bff8583720af54e08b5664111aa7e0c8dcf4f858372beb92960706e63ffe095f2f13a5ec37d730af5775ca0464129deeb9c6e08774c3f6616ab040d926db6d730ba50bd2832b42b460cb9045c8253d557216cf057a94b04b1a2ca88d55ce18c412bdcab98bd28334d77b2e4b90b148239c3b6e0bb70fdb855dc3eee08f704fb857dc16ae1d8d10b4bf6851ec2173d069bb1f05d7c1e4b985d2832b42b461fff7360827242b921dc90b7287d9419cabf39519c827b43e0608830ef18799c2cae16370ec6980db7e730cad0ad185bb4117a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xc4e5840082e943ffecaf906a9ae8142d9a08556cb285b4c166608f3060585a2c1a960cab0bb587bac3c5aab650aea85b5486120a350b4a85cd4166a1dab0fd58356413a608330ac782f2c3fa65fcf0f3a8560412220d4ed5b2f2be5baca43090ed585eac13a617d30659824ac2c5616f50686bf9941219dd65840082e94115a1fff657c8354c15aa1723068e823042e6a0b350bc187d441ab217a90ebc76596174a1fff657c8354d740a08b30415878ac2b5616f5218483434121afb317f32c5b0dd011be6585d285ffd95f29265065f87e9c10ce17970b7782f7c2fbe093f7d3287d94108aef84fd32c2e942ffe1fff657c8354d8c8a30e90639820cc14369591046f64996174a17a504568268c3ffecaf90b118354d740aadf955d2821b4117a0cbd055e85af43d7a0b630ad382e9c132e1d970fbb823bc167e16ad0bd1af2242eaa0c5f5dd287f5c3b72ee89057a828a4b1a21f0f1de4a9a24108a17dd2742a59142c9ea7a50b6982ecc785630e968c469e96174a1fff657c8354d1d11bba585d287ffc17923c2b68c46ae96174a08ad04d187ffd95f20d5352528780c12c60c670b338215c14ae09f70af785cfc3d5a0bad0baaac694146e0bc9062288fcc3dd615eb05f585b4c3ba60833056982ecc2d561db33ee7823d57bf1b1a585d285e943ffecaf906a9a729447e62deb0f75827ac3bd616d304e985f4c15a60bb30f2587d2c61d2c0450b2f876e4174a17a5657cae815794a0d190bee9ee3c14520af51de48f0ac9d0a1dd54b22826543c9e0cb9134f6f297740aee89054767296174a17a5657cae814108a15850bc282a3c2b5e9cf10497692962ee20ba50bd28268d95f2ba055b1285e343f1a0c4d055387a9c192e16970abb82dbc13be083f0baaa049417aeb7250422856142f0a0b0f0b57a73c4105db7258bd2876e4174a17a50fffb2be41aa6ba056a92834655a4ac045069687e7c195616ab057a85b4c3ba60a291de482b4c2b5615f30af593a14f71e964541fc6b496174a1fff657c8354c19ca86d8ea92c2e943ffecaf906a9ae814161eee89536c87e7c3c5a0cab0b5585b4c3ba60ad30ee5856ac2e9643091ad1afba41abd812585d287ffd95f20d5305e4834b4195616d305698f0addd81b625cc12a1095544a16d70b1b820dc3e8e0b6705aba1215808a21694fc26a896174a17a5657ca5094184e08170ef7af0943eca08450507856e515b1bc2585d287ffd95f20d5363228c3a418e60833050da564412dd9425f8128299c18ae84855ec2610963ee21f090f33bc094118d982585d287ffd95f20bc90622b1913e04b0c0105d285e943ffecaf90b118354c2b628bc50fb28211595b2d7c50520859842e8e15c70adcaeb63af8bba0555e2bef14168e1da7786c85c9bf78bba055ec2876442b2e9bf90b736af16158e08e76ec262f16174a1fff6322827242b921dc906b2833953b8a0ac70f638239d09099dc5c6e2a67143b220b474242637162ee216610ba38302418e60833050d8329c174a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x15b9734c82e943ffecaf90ae482f2461d217b30fd98274c3ba60a770659824ac145616cd042a85bd44051d315840082e942f4a08ad0bff87ffd95f2ba05650a87854122a0d150f138349c2c2e09170fdb85ebc10de161f0f0f82c7c2e3e0c9f0b4f87a7c1a021f0104d685eb5fc2a160f0adc8f0adb5920bc93d788f0f476d1fe1585d287ffd95f208450bee823d4174a1fff657c8354c15aa0d4b0ba587d2c2da61dd30be982ecc2fd616ab0ef58c3a5b311ca158bb882e942f4a09a30bff87ffd95f20d535f3282024148a164504a283514104e0a270ff38305c3b6e0d6f0bb787dbc15de1eef04f785bc42be208630baab3b941a3208450beeafb9414521db94c02833947856f9e57df29ee3c15a61fd30b69820cc1a961eeb0fd582c8dcfca0a95056a821543cdde7e58456b2be41ada0cc30f377ef9610020ba50fffb2be41aa625ff4ef2a4f9415327f51134f880fb27cb0ba50fffb2be41aa60bf316f5820cc11963d32cef2c2e94115a1fff657c8354c74861f4b046585f4c10661deb05f98afec2e45f9e5dd02829bc15ea3bc92742a59142b1e8dc10ee9824cc2c16096b40f28578410c23a96c0f2c22b42ffe65cedf72c2e943ffe0ad7338282f24c05dcee585d285e943ffecaf906a98303c2b72fae5056b82f25bcb1fae585d287ffd95f20d535d02856c5300a09c90fb283395dd12e6d90537879bc2d9a08556cb2b13942da60add0599823cc1816168b06a5832ac2ed61eeb0aeab75943c59) (ReplayFast.packedGroup 2 0x3ffecaf90f4682004174a17a5045685ffd95f2ba05698a826042c521e2904948331c2d8e1f670673826dc2b6e1e7704bb82ddc2eee0cf70b7b87bdc2e0298950fb282114126e15b91e15a7923312b17a5657cb7c54126e17dd604a876e4174a1fff657c8354dcd31c09585d28339461d22e7d0f8c77c56174a17a50fffb2be41aa6))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 36 ||| neg 39 ||| pos 42 ||| pos 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 36 ||| neg 39 ||| pos 42 ||| pos 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [23, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 23 0 2 (by decide))), (sz.lift (by decide) (m.bitC 23 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 0 (by decide)), (sz.holeEC 2 (by decide))⟩⟩, ⟨(sz.holeEC 6 (by decide)), ⟨(sz.holeEC 10 (by decide)), (sz.holeEC 11 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 13 (by decide)), (sz.holeEC 16 (by decide))⟩, ⟨(sz.scInitC), ⟨(sz.scPropC 1 0 (by decide)), (sz.scStep1C 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 2 0 (by decide)), ⟨(sz.scPropC 3 0 (by decide)), (sz.scPropC 4 0 (by decide))⟩⟩, ⟨(sz.scPropC 5 0 (by decide)), ⟨(sz.scIncC 6 1 (by decide)), (sz.scPropC 7 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 8 1 (by decide)), (sz.scPropC 9 1 (by decide))⟩, ⟨(sz.scIncC 10 2 (by decide)), ⟨(sz.scIncC 11 3 (by decide)), (sz.scPropC 12 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 13 4 (by decide)), ⟨(sz.scPropC 14 4 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩, ⟨(sz.scCapC 16 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 36 ||| neg 39 ||| pos 42 ||| pos 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106 ||| pos 107)) (b8 : f 8 = false) (b36 : f 36 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b92 : f 92 = false) (b103 : f 103 = false) (b106 : f 106 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 73, 79, 84, 136, 145, 184, 206, 213, 214] := by
    by_contra hno
    have : (pos 8 ||| neg 36 ||| neg 39 ||| pos 42 ||| pos 68 ||| neg 72 ||| pos 92 ||| pos 103 ||| neg 106 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 73 ||| 2 ^ 79 ||| 2 ^ 84 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 184 ||| 2 ^ 206 ||| 2 ^ 213 ||| 2 ^ 214).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h184 : (2 ^ 184 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h73, h79, h84, h136, h145, h184, h206, h213, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 184/2=92 by decide, show 184%2=0 by decide] at ek; simp [b92] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

end C5Leaf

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b92 : CertH5.Sinz.extAssign p w 92 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (92 : Nat) = CertH5.slot 27 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, false, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b36 b39 b42 b68 b72 b92 b103 b106 b107

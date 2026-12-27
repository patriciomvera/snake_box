import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
        Bool.false_eq_true,ite_false] <;> omega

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
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree 31 hp0)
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
  rw [hg]; split <;> simp

theorem prefCount_le_total (w : List Nat) (i : Nat) :
    prefCount w i ≤ badCols.countP (fun x => !w.contains x) := by
  unfold prefCount
  simpa only [List.countP_eq_length_filter] using
    (List.filter_sublist (l := badCols)).sublist.length_le.trans (by
      have := List.take_sublist (i + 1) badCols
      exact (this.filter _).length_le)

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

theorem lift {c : Nat} (hlt : c < 2 ^ 562) (hc : Valid (assign p) c) :
    Valid (extAssign p w) c := by
  obtain ⟨k, tk, ek⟩ := hc
  have hk : k < 562 := by
    by_contra hge
    have h1 : 2 ^ 562 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : c.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt h1)
    rw [h2] at tk; contradiction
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
  · apply right; apply posOk; rw [ext_hole p w i hi]; simp [hw]

theorem scInitC : Valid (extAssign p w) (neg (holeVar 0) ||| pos (sVar 0 0)) := by
  by_cases h0 : !w.contains (badCols.getD 0 0) = true
  · apply right; apply posOk; rw [ext_s p w 0 0 (by decide)]
    have hp : prefCount w 0 = 1 := by simp [prefCount, badCols, h0]
    simp [hp]
  · apply left; apply negOk; rw [ext_hole p w 0 (by decide)]; exact h0

theorem scZeroC (j : Nat) (hj : 1 ≤ j ∧ j < 5) : Valid (extAssign p w) (neg (sVar 0 j)) := by
  apply negOk; rw [ext_s p w 0 j hj.2]
  have hp : prefCount w 0 ≤ 1 := by
    unfold prefCount; cases h : !w.contains (badCols.getD 0 0) <;> simp [badCols, h]
  simp; omega

theorem scStep1C (i : Nat) (hi : 1 ≤ i ∧ i < 21) :
    Valid (extAssign p w) (neg (holeVar i) ||| pos (sVar i 0)) := by
  by_cases hb : !w.contains (badCols.getD i 0) = true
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
  by_cases hb : !w.contains (badCols.getD i 0) = true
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
  by_cases hb : !w.contains (badCols.getD i 0) = true
  · apply right; apply negOk; rw [ext_s p w (i - 1) 4 (by decide)]
    have hsucc := prefCount_succ w (i - 1) (by simp [badCols]; omega)
    rw [show i - 1 + 1 = i by omega, hb, if_pos rfl] at hsucc
    have hle := (prefCount_le_total w i).trans sz.bound
    unfold kCap at hle; simp; omega
  · apply left; apply negOk; rw [ext_hole p w i (by omega)]; exact hb
end SinzModel
end CertH5.Sinz


namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 4496351235) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 13087318147) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755)))) (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 22541666164743) (.fork (leaf 22541666164741) (leaf 79791760605864921497911300)))))) (.fork (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 79791760605869320014209030)) (.fork (leaf 79791760605869320014209028) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 1155085)) (.fork (leaf 24740957888517) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)))) (.fork (.fork (leaf 81000834017453136398098442) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 1171471) (.fork (leaf 43432789794823) (leaf 43433863536647)))) (.fork (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759))))) (.fork (.fork (.fork (leaf 120295719893927177397289094) (leaf 120899075936032527735685256)) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)))) (.fork (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))) (.fork (leaf 14844816416771) (.fork (leaf 45631544647683) (leaf 85222151577731)))))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389)))) (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))))) (.fork (.fork (.fork (leaf 46731190509573) (leaf 46732801187861)) (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 86321931657349)))) (.fork (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136283269))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))) (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47830836371463))))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 47832446984199)) (.fork (leaf 84023517546404981246148614) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118209782145159)))))) (.fork (.fork (.fork (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 13745439023113)))) (.fork (.fork (leaf 48929945346069) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 119307280507029) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))) (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1946378251) (leaf 2080595987)) (.fork (leaf 2080595979) (.fork (leaf 1812094987) (leaf 3959644179)))) (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 14698127515))))) (.fork (.fork (.fork (leaf 10671579283) (leaf 12550660251)) (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))))) (.fork (.fork (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 88521223397525)))) (.fork (.fork (leaf 86322065875085) (leaf 121506572230805)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))))) (.fork (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255))) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 105014032031887))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122606218076303) (leaf 1318945)) (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657)))) (.fork (.fork (leaf 106113677910169) (leaf 106113677910161)) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 106113677861009))))) (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))))) (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894341157) (leaf 55528357404677)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 125906229436549) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489))) (.fork (leaf 22542605918217) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))))) (.fork (.fork (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))))) (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 33538124898341) (.fork (leaf 59927477723179) (leaf 59927477723149)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 130304812884109))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 34637770743847) (leaf 25841409253391)) (.fork (leaf 61027123585067) (.fork (leaf 61026049777679) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 131403384971407) (leaf 131403384938639)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 1450033))) (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737)))))) (.fork (.fork (.fork (.fork (leaf 106114751783057) (leaf 132504104607919)) (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))) (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 29140480991253) (leaf 33538661720085)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103915996995749)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134702859460787) (leaf 134702322573477)) (.fork (leaf 134702859460773) (.fork (leaf 134702859460757) (leaf 134702322458773)))) (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))))) (.fork (.fork (.fork (leaf 1499191) (leaf 34638307680295)) (.fork (leaf 34638307680279) (.fork (leaf 30239992635415) (leaf 65424633258007)))) (.fork (.fork (leaf 34638307581975) (leaf 65425170161703)) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 105015642841239) (leaf 135801968418983)))) (.fork (.fork (leaf 135802505322663) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))))) (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)) (.fork (leaf 1515577) (.fork (leaf 35737953558569) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553))))) (.fork (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67623924949019) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))))) (.fork (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 139101174472877) (.fork (leaf 1564735) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 64) (leaf 192)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999)))) (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153))))) (.fork (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))))) (.fork (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55531042021381) (leaf 97926681079912863791333380)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 117111747289221) (leaf 1630279))))) (.fork (.fork (.fork (leaf 56630687948871) (leaf 56630151012359)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (leaf 127007083520135) (.fork (leaf 137221566992417901034094726) (leaf 128107668906181))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))) (.fork (.fork (leaf 59928820162629) (leaf 44535388872717)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 130305886871749) (leaf 130306960629957))))) (.fork (.fork (.fork (leaf 121509793800333) (leaf 130305886822541)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 52232238784583))) (.fork (leaf 61028331806791) (.fork (leaf 44535523106831) (leaf 61029271347279))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61028331806735) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)) (.fork (leaf 1712209) (.fork (leaf 53331750412365) (leaf 132505178579145))))) (.fork (.fork (.fork (leaf 114912724066449) (leaf 132505178579089)) (.fork (leaf 132505178546321) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)))) (.fork (.fork (leaf 1744981) (.fork (leaf 51132995625029) (leaf 64327672045651))) (.fork (leaf 51132995624981) (.fork (leaf 64327135158341) (leaf 64327672045589)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 134704470319301) (leaf 134704738771093)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 1761367))))) (.fork (.fork (.fork (leaf 52232641470535) (leaf 65427317907539)) (.fork (leaf 52232641470487) (.fork (leaf 65426781003847) (leaf 65426780905495)))) (.fork (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 135804250415303))))))) (.fork (.fork (.fork (.fork (.fork (leaf 119311441649815) (leaf 135804116066455)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602720521998090390)) (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 53332287348761))))) (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526963769369) (.fork (leaf 119311441764553) (leaf 136903762043093)))) (.fork (.fork (leaf 119311441764505) (.fork (leaf 136903762043081) (leaf 119311441666201))) (.fork (leaf 136903762043033) (.fork (leaf 136903762026697) (leaf 119311307448473)))))) (.fork (.fork (.fork (.fork (leaf 136903761928345) (leaf 142662397308512430458568856)) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))) (.fork (.fork (leaf 67626072694811) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))))) (.fork (.fork (.fork (leaf 1810525) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 68725987057741)))) (.fork (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 143871470702081848601378972))) (.fork (leaf 1826911) (.fork (leaf 53332690001999) (leaf 69825498701911)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332690001951) (leaf 69825498701903)) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 144476007398866557538517150)))) (.fork (.fork (leaf 1843297) (leaf 53332690051153)) (.fork (leaf 70925010329693) (.fork (leaf 70925010329681) (leaf 70925010313297))))) (.fork (.fork (.fork (leaf 53332555735073) (leaf 106390194929471084095537232)) (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471083827036192)))) (.fork (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226))) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))))) (.fork (.fork (.fork (.fork (leaf 6778806339) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))))) (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787))) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549)))) (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311)))))) (.fork (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227))))) (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66527500754985) (leaf 66527500738601))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 108807751488355205487820872) (leaf 108807456308923179341512744)) (.fork (leaf 108807751488355205487591464) (.fork (leaf 108807751488355205353373736) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249))))) (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136904835899561)))) (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185)))))) (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (leaf 68726792429613)) (.fork (leaf 110016824881924623630630988) (.fork (leaf 110016382146554406048989228) (leaf 110016824881924623630434348))))) (.fork (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 1957999) (leaf 69826438291535))) (.fork (leaf 69826438291503) (.fork (leaf 61029808201775) (leaf 69826438094895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110621361578709332567834670) (leaf 140203907735783)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 149311194236051052899713198)))) (.fork (.fork (leaf 149311710744885116767158446) (leaf 141303419363565)) (.fork (leaf 141303419363561) (.fork (leaf 141303419347177) (leaf 141303419314385))))) (.fork (.fork (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)) (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)))) (.fork (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))))) (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))))) (.fork (.fork (.fork (leaf 68727329300565) (leaf 68727329169461)) (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389300) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 134705544077493)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))))) (.fork (.fork (.fork (leaf 69826975162455) (leaf 69826975031351)) (.fork (leaf 65427854778423) (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 151729562424653919393988822)) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))) (.fork (.fork (leaf 66528440393833) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16980599003) (leaf 16980598971)) (.fork (leaf 17114816755) (.fork (leaf 17114816731) (leaf 17114816699)))) (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))))) (.fork (.fork (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261))) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))))) (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067180253)) (.fork (leaf 139105067049149) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))))) (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023611969)))) (.fork (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 141304358969537))) (.fork (leaf 141304358904001) (.fork (leaf 141304224751809) (leaf 141304224686273))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141303956250817) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4227337)))) (.fork (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4227341))) (.fork (leaf 4243725) (.fork (leaf 4292877) (leaf 4210959)))))) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))))) (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4309295))) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683)))))) (.fork (.fork (.fork (.fork (leaf 4358451) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4358453)))) (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4227389) (leaf 4243773))))) (.fork (.fork (.fork (leaf 4292925) (leaf 4211007)) (.fork (leaf 4292927) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4358465) (leaf 4227397))) (.fork (leaf 4243781) (.fork (leaf 4276549) (leaf 4211015)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260167) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4243789)))) (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4325715))))) (.fork (.fork (.fork (leaf 4342099) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4342101)))) (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567))) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))))) (.fork (.fork (.fork (.fork (leaf 4342113) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4276581) (.fork (leaf 4211047) (leaf 4227433))))) (.fork (.fork (.fork (leaf 4276585) (leaf 4309353)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4292973)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4227445) (leaf 4211063))) (.fork (leaf 4260215) (.fork (leaf 4276599) (leaf 4227449))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))))) (.fork (.fork (.fork (leaf 4243837) (leaf 4292989)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991)))) (.fork (.fork (leaf 4325759) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))))) (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4440453) (leaf 4407687)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))))) (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769)))) (.fork (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (leaf 4538779)) (.fork (leaf 4440477) (.fork (leaf 4424101) (leaf 4440485))))) (.fork (.fork (.fork (leaf 4473253) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4440491)))))) (.fork (.fork (.fork (.fork (leaf 4489643) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4407731) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))) (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4407751))) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))) (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))))) (.fork (.fork (.fork (leaf 4407763) (leaf 4522451)) (.fork (leaf 4440533) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4424153) (.fork (leaf 4473305) (leaf 4522457))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775)))))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4440549) (leaf 4407783)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424177))))) (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4456959) (leaf 1204235))))) (.fork (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))) (.fork (leaf 11275427880) (.fork (leaf 11543863340) (leaf 11677319179)))))) (.fork (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214255627) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))))) (.fork (.fork (.fork (leaf 14362435670) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543928876) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 1531923) (leaf 1204283)))))) (.fork (.fork (.fork (.fork (leaf 1532051) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 14362001427)))) (.fork (.fork (leaf 14362501206) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))))) (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883)))) (.fork (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16644202616) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536)))) (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))))) (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 117657945423896) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))))) (.fork (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11544059948) (.fork (leaf 11678277678) (leaf 12080930868)))) (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))) (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 745507)))) (.fork (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925283) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 11274772520))))) (.fork (.fork (.fork (leaf 12550733864) (leaf 13087604776)) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 11275165736)))) (.fork (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272))) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 12550766636)))))) (.fork (.fork (.fork (.fork (leaf 13087637548) (leaf 14698250284)) (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 11543666732)))) (.fork (.fork (leaf 16308863020) (leaf 136350985551916)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 14698266670) (leaf 15772008494)) (.fork (leaf 131953073193006) (.fork (leaf 16308879406) (leaf 136351119769646)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 12080341044)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698315828) (leaf 12080472116)) (.fork (leaf 15772057652) (.fork (leaf 131953475846196) (leaf 12080537652)))) (.fork (.fork (leaf 16308928564) (leaf 136351522422836)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))))) (.fork (.fork (.fork (leaf 13087719478) (leaf 14698332214)) (.fork (leaf 12214689846) (.fork (leaf 131953610063926) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))))) (.fork (.fork (.fork (.fork (leaf 14362828886) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 876603) (leaf 1925179)))) (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139))))) (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912)))) (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16644595832))))) (.fork (.fork (.fork (leaf 14362042454) (leaf 14698594390)) (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 14362239062)))) (.fork (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 876635))) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339)))))) (.fork (.fork (.fork (.fork (leaf 16107044955) (leaf 16107921520)) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163)))) (.fork (.fork (leaf 1990875) (leaf 16643981403)) (.fork (leaf 16644792440) (.fork (leaf 16107044971) (leaf 16108052592))))) (.fork (.fork (.fork (leaf 1990763) (leaf 1925235)) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552)))) (.fork (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 113) (leaf 96))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xfff42c6171d10b4c05a805a7016a414fe8ffe2e5d81ff01d7e077c03d103eb81f8e07f107f783fe91e368fd642944090ae3f811f914fe8cba6e46a128480fe5ca42e53216d816dc0eb7077783efc0fe80f1743f4a1fd909ec058a0306cbd2853fb7286e5143e7c0fb5681e09ed7282828c1e0214fe8b9b465d372590bbc0630076301ff91e3c858ab37f5c9307e781d914eac29fd0d00060d1d18a14a00f12c74682b648ca209c923787d16419e1bdd04bf11f9e0fda48b0029fd812285555b730a7f479783cec0f4007a507a72ac8c0f04860d029404581d18c29f914fe8ffe07ffb6f5119ec0cf7033e033e8150e0a8e02a482a58152e415b20bf95c2883005c2d476701da01e5e0799079d03cec1e7e07a003d121e900f4a0f4e49da049691b8e86e443410341c0d2806c90367034f822c048b15f2c970dd149e060e05c702e3c74628b5a02d803cd90f04b49b5ae52119011ce046604670d0f20de429fd9162be59052781838746285b007ffa1e09b80b04e21ffc5bec2e14b05487f757000b842c8ca1bdd104e491bc419e07e7adba87ff03fdc0ff80ef703be03eb81f8c0fc703f801fc41ff4b0b4092d290c07cf88dc7437221a081a0e06c90367034f81ffc0fff45ad016c01fac8f1b51f22ca450b8c334e19a7a12687ff03ffd0b0c0b8e05c796fc81fee07fc077b81df01f5c0fc607e381fc6df5523286f744139246f106781f9f52ca1ffc3e8b1fdf0ffe2a5901fc01ff493b41f3e22d680b605bde47eb23c6d71b4d26e1ffc0b5a02d803f591e36b49b5ade075801eb49367aee70ffe2de4a14a41d4e0edf079701f380fa20fa703eb21f614ebc23ed14fc8a7f432e23ff81ffedb4542d902d9816ce05b403ac83ad80eea0eee079b83ce80fa40fbb07df03f6c0fdc07f043f903f98b71e851a055395f1c0b9286ce46cf2367d0d040d07034281a040da206a1036501a580d4c06e12dcc81fd582ac852804a38f16853f229fd1ffedb7d07bfa14940a480f1643d52251edabd6dd5a9660a7e453fa3ffd0b928d9e46cfa341c0d0a06ca037096df40feac15643400251c53543c5a14fc8b9a428f031bc0cac85904657a2f1aa2b429f914fe8fff6db6a1284128e0f16427b3eea87ffb0559172c86ce46cf2367d0d040d07034281a040da206a1034b01a9814fc8a7f6da783c590a405b5703d5213d60f042e6926883bf74ff30e8d511de85f40b4a955a853f229fd09ec41e003d5228fc77eeba354323102443f4429f91ffc5a85428d01520b6340ff703fe03af81d7e0ef703be01e840f440fae07e303f1c0fe20fee07f796c9c1ff4db2b07ad228e8147d064213360588060f8c2c2bb9c29f91ffc0a3f028f014701eb48f8647cb2c2c00b10218224698969205c429f914fe8b9b465d36c210bbc0bbe0318018c40c640665033303b181dfc3e70451f81eb909eb381a14fc8a7f465d36bc90cd0075a075b81dd81dde0f3b07df83f781fbe0fe7209ca2b9c194e0a3f07ab213d48bb285869b9f0a7e453fb6a28b5585ae4430803aec0fa807e103fd21480147e0f57427accca853fa2b9cb5b8415b07fb03edc1f9e078053ad0a7e4290028fcb5ac874803b8d7bb985816aecb59c8866074781d581d7441e01d370a7f45cdb6b0cb58a8bba078d21eb1129e0589a57d5abf43bf52ad83a603ab80ec40589a9895abc43f3107807adc1626d56c11f919748a56052b814b00ea8077007cf81f541e1e87a8460f1119929cd16b615cf373e08028a7e453fa2e6d12ae04ac04ad83a680ed00f2f07a721480147e051c03c121e450f2884f5023f229fd0b12094f04d3238590e188ddb0378038180e3006fa022624984091c893f55870a7e46538dee983368a3e919108fb453f229fd1ffc0fff6be3212840944094604a382a180a8c054a2d33a31680ec00efa03d201f640fcc0fe703fc83fdd0f1c8485434c21a081b7e15ab2d040ffb853fa3ff8b35e59bd2d2f21e891e9c87824294419b847da29fd1ffc5a0a03fe03af81d7e0ef703be01e841f5c0fc607e381fc41fde0ffa478da12150a500698434ca1a690d040d07034281a900d6206b50342036980b105a27453fa3ff8155c04f01858227980f748f6642d80dfe808f884621c12217f8529487324733aa51c0de00de707c321c101bcce0a21ffc10ce10b3016c06f7c37fa07eb211f111f484620453168694304a52a1ffc357e4ece880083b3c3854063303e19196ca60707ad227f9190c0f96428921338ebc416284285680e0d00a6aa14fe8fb743400183596ec100508fc8a7f427b167c10820086e04378123012340ec603b221d2956fea174037c2376c0e60230862410a7f6cf2a3bbc1f7e07f403fb23c5d0d0005280306816c14dd411f914fe8cba6ceca295814ae0f9f03ed03c3d1f6e85280340414b8200a29fd1736d9cd455d02aec1f9c0fcf43c4a1a000a50060d6eb90a7f45cda32e9b39059c253a90a7f477f01e010ecc86800306a28b831803c790ffc86800306b57e853fa3ff80c200f3f03ea01f841fbc0fee43fc01fe909ec068002c50183592ac29fd1ffc59a3430803aec0ef40f3f03ea01f841fbc0fee43fc29d6847da29fd1ffc597303fe03af81d7e0ef703be01e840f440fae07e303f1c0fe20fef078da121581de30b0034c21a650d348d3747ad21a081a0e06850344029381b7e06b506af036981b9c57d042ff0162091a64ede026aa3f59ac02097e07cb305cd191e247913dd0401447da29fd17348b9b432e364c509500957025603a5c1d340ece03b403cbc0f320f3b03d001e940f0484856077813d80d308699434d234dd0f228682068381a140d100a4e04d321aa81b7e0dcf06eb036981b9c0e16438635f411bb606f002ff03a180df4073908078162881da9024044d218b118ae8792421c81850187409be66dd02f1c424c065e5d448cee820022e691ffed7cf2c3e216180b90592042ad015700eaa040510aba1a610d0406910364a4f6853fb645d10cc0e8f075301d580eb40eba03b0d4b18200a23ed14fe8b9b4242a1a610d32869a469ba1a081a0e0685034401aa81b7e0dcf035a837581abc0da606e71638d15740abb02af01e601f3e0fbf03f103f380f12c0ef2be8213d80f5285fe0527089d90e428e46668381bc01bce15f4037d01ce40e1c07b0444d218b109ac843942510a7f465d36359199c0ccf079f03c69562c40ef2be821eb10bfc0a4e404f0401423f3620881de57d05858017f8b194886e043781230123521c608fc8a7f45cd219711974d8b52c4fa16d416de0eef03fa03c5d1eac8a4e211d01fa5855805d542f0902d59b7493b208fc8a7f45cd2197119748a56029601dc00fb40f0f43d4229382a1c531828ef81f410cac8bde0322017550cbc85e19b750a7f45cd22e6d0cb88cba6c42a18c00c620632077f03c790f5cd7fb45271234c09ac84ae2c45218d80c6825be7ecb0656464781f31458a4dfb0f890401423f35f9c53fc29fd0e980ecf03cb01e701e8f52c614fed8722c3521d301d9e079603cc01e701e7c0f4753ad0a7f42ac83ab80ee40f9e03ef01f800fcaa75a11f68b9b465d3614917740cce066783ae80ebc0ef6158b012150d30869a469ba1a080d0a068806df836981b9c57d042ff016263e1c100511f6847e6c212104010cc086e04378123012340ec615898121581de074e42c4c7d28200a29fd1736d81f455d02aec0eac0ee607cf83efc0f12b940427b01a610d32869a469bb03bc0d040d07034281a200f5286ce06d7836fc1b340da606e702938afa0d7f202c483ee916b7352e14fe84f62c0c23a3c1d4c075a03b0a9d5847da12150d308699434d234dd81de0682068381a140d1006ce06d7836fc1b340da606e715f410bfc57f202c5029fdaff657eb477783c5d1eac87e945275318853fa32e90cca0666077f03c790f5c87ec45274ede87ffa2df80b9285ba23eca4a610c8902d60802847e453fb5f8849e2889f022801d998d861daa08fc8a7f465d23ffd14ac052c03b803c3d0f508a4e0a8714c60a3be07d0432b22df80c8812980b934c8a17350a7f444d81d201dbc077103bb01de41df6a75a0b0ca7521ffc57b8444d81d201d9c0ede03b881dd80ef20ef7477da9d7853fa1da509eb178611f68ffe07ffb472caf42876003b101df80f4807d903f303f9c0ff20ff760aaa56ad1b7e86e1434101a140d300d9f2a59c1bf87ff15e4d09500e9603cb01e781e7c07a160bfa329c14fe8ae702c4813da6e7c3ff8ae12415b2b8515cf00ef807a207d703f181f8e07f107f703fbc1ff48588053fa3ff8ae860ffe2bbc35dac42cc391b42d802d681e36ba8c1fad0a7f47ff04d9c1eb48a4f208d0746091a62047026b21355aec8a166474321d110e8c8ddb03780379c0df117c60802847e453fa2e6d72368b5a246e82b7d158c083f05dfa2fd8099405fc20932209d0cb28ddb06efa1be01c1c0e360378049840e08048e4ac18894508988440049f812f90a041562155c391b42d802d681e368fd65d4630b08200a2e6dae20882604ab812b00ed00f2f03cc83cec1e7e07a0020702edc1e9cab2302c4829fdae4e899b027b48b1853fa1e4509ea060e05278e8c5134e8e16438621c391bb606f006f3838181c7606fa039c839180c588b5a056d02b7d0af289467d1637ba20cf1237882720fcf53af0e9774b70ffe065395bf90c200ebb03bd03cfc0fa807e107ef0a75c7f7429fd1ffc54be4473154950b0c56ef443303a3c1d2e0ea603ab01d681d7454b11d7d047e453fa2e6919748ffe2a9513300acc2891b052b0295c0a580a5a03aa01dc01e5e0f9f03ea83eb9121c066103d4213d4183c566f2b64a15540a44052407c723ded115e568d1163832bd0cac8f5f45ef4adf853f22e69ad180f7b445795aad1bb60e16038881359095c568d2278032bd0cac8f5f45ef014b895be484444ff28b15a2920bc60358a1a140d04069a035701b1aa9b437680e3007300200a2e691736d68d0657a1959190c0bde242221780177ed6960413b39a41ebecadf07c72132428b413284a028516070ba3e391bbc4adf0389113c07afd574cb45d0484ad0c8ddb2b3982b7dad0215c61c2c0e77026b225d8097559c21ffe85c406ed0391c0e601dc4470ba1c351bbc06f20727039781cb645830b63040145639599a27441902b31c29fd18cc0c6f07bda1490080295e0425d1598d1bb60dda22778827837e01c5a267c100514fe8b9b47ff158a912ae04ac04ad03a680ed00f3b03d001e890bb20791427a8307809a88e1643862376c0de00e06074301be80e7215830807811311134862c421c823ed08fc8a7e465d29a6073e21261030d01e49091c8669424c0223c127e0ce6098283c99911c84ee0537815311aecb2441aef0ffe2aa703afc0ef80fc703f883fbc1eb4b0b007ffa2c3814fe8b9b47ff157e1165e48d310c109690ac020f964647958350c6c0c6f25c0a3e1917b6052426af0fff68bea195908aa0dbf4370a1a080d0a0b7e10202367c0b1c2e5a14fe852205cdb234c43043044246e8135560f42b7e14fe8b9b47ff03f599f86c8d310c10c1107ddaa5a42ab583e1918de08af2ad0215500a440f966ae282efd15ac557f056fa1351157e04ae2ae9819590c8a55d6434101a500d6206c9a161065c43630371ea9c436fd0dc086e246e321a081a0e0d0e034401ab80d8c06b20365034681a5f550a0802847e456302b7d15ae55af437c21be51bb60dde06ed0391c0de80e4e072f0209d15cc043e04bb82bd956c4849508410a7e47ff049840898889a4220010f81ecca278429712b7d111e0c8e03dd2882c32b411f9173684d5426b355fc177e9f0f44bb82b181bb486ee46efa1bc515be8ddb06ef01bc00de40ad702d002cfc0df0070a038c81c100e2a12610ac1813e044f0844c4447824fe51ec100517368ffe05ed82b58099205fc026502fd815be8f96456392b7c104ec12647b32377d1bb6044003782f33853fa2e6d0a483048663e3234409aa84d646ed81bb91bbe86f144bb012e80df00dde037801bc8177e9261072b81c100e5205fc0265089e12b060b17120b044c853fa2e6d1974d54445dd033380ebc0ef603d6213d63e24c2c02993372a080088af023b2211810be882f0a0422c9913ded17d2519065e494650ec853f32b7c0a5c09ef1162a13f10d0a0d6746cf81a20a7f00d979e810ffe03cc83e780fc0549e1f8d0400453fa2e690cb88ffe07ffb54090ab2055a055b02adc0eaa079907cf01f780fc00fc66a3d013d80b14476e66e7a17f80c12060402dc845c9195e85cc430a033580d9c965b4341030e88bdc29fd1ffc54c11226153c910cc0e8f074b83a980eac075a075d03af91d3684f5121f45f88200223ed1ffe8ae7185a10d344860547a0a4e2c4f0624a23fb4367236790d040d07068f81a600d8206c403660371c0dd406e802b9107dc251854d360fd221180b84d6f6080088fb47ffa1025115c082f20fca11d9164c8b7620e28fee4090a8cae424cc5e98200a10400ebd33ea14fe8ffe2a5dccc0853fa3ff8a9608866074783a5c1d4c075603ad03ae853ac3afa0b0c0a7f427b29d4820022e691ffc548f42ac81568156c055c075701dc80f320f9e03ef01f801f8c87886a4da16181ffe916005874dcf853fb51e8842407dc6a48a2a9c0a4a470043df217f921fc2d6c908b08121ffc536f075f81df00f440fae07e381fc41fde0f1b4573829fd1ffc53e507ad22938a852434d2a34151e8816b51d61b7e86e1434101a140d3117f21734d469434101a600d8206d122fe215c80baa868503709075065741b38a4e5513c8ede0b9a432e23ffda8ac0b9742e6219d00b7415a7432f21a080dca8dbf0342832bd1b4c732a173486ce46cfa1a080d0a06d10370a5c0853f229fd17348ffe07ffa18d8a85e85ba02e621b391b3c8d9f43410341c0d0a0dc7036501ba00dc20caf42ff0178483ac4dba4a2983e590a620f8647b3213c8817c858891a7065c6a15a91590c884e5e1ffc41571fad05860200a29f914fe8b9b47ff0c2c0129e3ef318220e25491a625a4276f0135509ac8fd6646e825f815be8abf056382b18177e8bdb04c78132409944b8143dd23e59104e86360647829bc1bbece96032b21bc021180f8646dfa11e512de0682045303d999cfa84eea2830b9a432e22f780c884844432f22f180bc208fb47ffa16e8172c85c002cc812150b20a05146cb21a14374c29fd498440ef242a8ac78a7a889db055394f5d14fe8ffe04f303d99a63b4f561ffc245620488fd6853fa3ff8129e3ef3182214f1c8bf8a456034283f5945008b5b0637c1519c4a83ff8a76a85fe0ff321b450d040dbf29de03f5916b64be21ffecd3c45bf102c90c880b761db806568200223ed14fc8b9a432e23ff81ffed38c5d1e934f116fc416d465d8e9210c880dbf437021b8916ec068206838343876e00485434f035180da206ea036a836d81a9c0a77188eb21300afc0580061d9082d2640299f270485d585cda3ff81fac8b5b2063905451f2c8c6f1f882859108800dbf4370222690d040d07037c21be50d8c06ca06ed8377825180dda07238393898900ae613c90ade88b002b9ca40e52ce29b4a1f8a95a54c340b12047e453fa32e99b8ad2b5452b014b014b4075403b8019840f50c0ef242a8253c29388a7e453fb4cfd0c280c3707afa277ca63a07d06996a29180a4a0f8e47bda31bc0a5c095e11402fbad0d0a1ff743540355c14de841e14fc8a7f4aff03d7d13be531d03e822d6ca65a85550523014941f1c8f7b44af0fbad0bfc1e8b0c59531842ff040bd0c1225614398335241bb60f7b437c038380e2c0e77044d2190080fc141611f68a7e45cd2197197e43ffe0802c5f945ad844a81c7e872146ed81bc01bb406fa1091082785cda32e90c22061206130309c199c0ccf03af03bd80f588f1a6077921540b1247b21f79823ed14fc8a7f432e23ffd8fa2a17a0a7d231590bfc0aa602aa857f80f6489df0e4a335240f84c79b03f52e8f49a78c16d45bf032ec7490864406dfa16e016ec06820242a1a780d9806ea024c082b0774c9b37642602b6c0f72857a444701c991bb71eee14fe8b9b465d2266ca57a8bba030881848199c0ccf03af03bd81e348a4e02c491ec8183c809e08fc8a7f695a01624a56a8a4e2959a1232660c3c3e660c3e7e955c32e9a55a45d96955216180cd1330608fc891602c4cdcf823f232e98bb285862660a295814ae052c052d0243809120661066383c3d183c0a7f44a785438a44e840145cdb498c09aad27c05dfa186012ec097729452376c1bb4448f104f0401437c01bf01bfc0e3f07378113108c21f0f43152215808f28ddf44ebc0ee85cda132417ec0bfa07c7349bd1bb606f8071f839bc11348adf42bc862a87ffa17101bb40728072f9288c162e0b8707bdb2f4818de4e960fa10401453f22e6d1ffe85c4070b2385d0e18870e46ed837780de00de706ed01c601c8e0e0f0389038b81c9c0e5e039e01be80e720e460573113c016f6089a4226317e486b00f5f648e210f80fa08bbf4320012f9157e05790413a2df817b6050643153115c111c4b814453030e81f1c87b6431b0323c14de04ee28a08195929c2594208028fff42e2013592b740e16470ba1c310e1a8ddb06ef01bc00de40dda0723837e81c9c0e5e039e01be80e020ae605bd822690898c91c421f02b18104e86400215014162484100514fe8b9b44130255c09580e9a03b403cbc1e7607a0020702edc0f04d1d64527147d00b12094f81db0b2f053fa1624129e09a6470b21c310e1c8ddb03780379c1c760e86037d01ce41c8c0ada080782269183c29b115bf0b9a45cda31980c6c0c6f02eaa3ded17b64890177f040145cda255c0958095a04ad83a680ed00f2f079d81e8245042e6d19748ffe02ef02ef818b406300318818c80cc80665033301d841d8c0efe07a381f940ff00baf02ed019880ff8be7068d701eb999800f1e45738ac428d3c29fd133604f528d4a307a8d343c7915ce05899e7f0a7f432e23ffd11cc518168c3a18d80c680c6f1d4481f110a480b0f2469885e809ac84d5425d025f8a04a86820367036bc1b7e4c6245bf14274172c87cc641c13a0832f429fda2f28524242c21f11115f45f615ce0b0f2469885ea8a1c323c119c0656511e8476857382c3c91a6217a026b21355a28684ae047da3ffd16fc5159032b236fd0dc28dc64b45b07610d04068503440d7781a3e0698034f0371c1b3e0d2f05cb22dd8667ac1e6090b0c8f032201f31a2a607c4425d509d853f219711ffe88af28a4819790b740a5f05cb2457d162c371d0dca8682034281ac41abd32fa9f86d061a2790a7e47ffa16e80a621164164f0a7e453fb4234a24685550292121612b6e0c5743e221ed1187408af029712b7d8bde8c8e0341019590d8c0dc70c4e81b81251811610b250400447da135909aa84ae04bf143490d040d26034f01ab80d8c06d106dd8371c25185101032b21b810dc286e260ec2341c0d0a0d0e03650367c1a3420350242a82b0292e085f420b41fc820021971a1ce07c44457943b00cbc864504f7813f90d648d67468381a200d2a06e006cb811d9195ecf4e4423417b853f23ffd0b740a5f22b10592853f22e690cb88fff44b7812e8a13a07b443e6232380c8a1592432f218540b7405312437b429d178c06e948690590847da29f917348694035881b241b7e0dcf0657a195917bc484442f082f18a16007c4425d14274a14e87cc437221b951a0e0685035a835781b1c09ee0946080d4164c84854473814e050f422bc08ec84fe45932285c251889ef436421a20358429f90cb8896f025d01ed1a13a07cc4322819790a6336ea14fe84c60922a37690ddc8ddb06ef01be00df807160737049840c480460062ba2a98b104100117348fff434c21a650d348d36469ba1a081a0e0685068701a200d9206ce06df81b140dbc068406c7036181b9c149c4657a19592518057205ef12111178c41d602c822c9990b007cc464ba1714115c04d54263010251eec84240443a4c38200229f914fe8b9a432e23ffd0c6c0634063781f110a4804d6426aa25bc12fc07b46812a1a080d2806ce06df940c50d32869a469b234dd1a0e0685068701a200d2006c506eb036981b0c0dce0ac9215c80cbcc10d45ef02f7c0bdc05c1188ea161514ec0a7761b90b9a432e340990d08cc94434281950908885ee037293f7832f54036812489427e5419710d380dbf0657340600cbcccae20868339c0f9895926062cfed85cd21b910dca8d070342835681b4c15924647017c49fda1f3208008b9a432e21950908885ee27e521a081a2e0694034e01b240d9c4fde032f21b910dca8d070342835680d6a0d5e06c7027b825184fed03e621445118e0846094c107e442fc29f9098c04c8122f049151eec8ddf42770c7e40de004ea4382029b82b06108c145d08fb453f23ffd0b820b9645bb02c7c090a8476424c81268118e311d43e621bb1098c0d0e07bb2356c09dc13aa0da20dc70375139f40f9884c61fdc8f768a5885a2c98bccf7727d6218d09f6e14aa434a21a080da20dc79913065c47ffa1a611a6e8682034401a501b9c08ef432f22c7ccefc10011734865c432b22f7890888bc627c321a610d32869a469b234dd0d040d070342834380d100694036481b140dbc0d8e06c30373811de88ee587184a300ae441d6045701641192e840949698339c084a1616080088fb4a5521a514860a4204341023f80d3c06c606e3882b025181497101c8409847da2e690cb88681468321a119eb00682068381a140cac8694036001b140dbc069a036102f7811de88ee5144815c890888455265e81215192e88c6024c8339c82c416161ffe8681434221a080d0a0694034d023bd45120b1f172d08fb45cd219710caca03505ef0325d090a9592433a819d0178c093a44738b2689460b26853fb3968129e0a7e453fb234c42f44f1b42aa82918149c0525031621f310f5c87c4430a030dc81de4855063781ed14500895e04ef814b80d0a3eeb4ffba34fc0dca45fc45ff082b00a721298968f4ee103e233c200f5ca4c22077921541ffecede03f6291599daa8636031a02df89a78ba891df822dd9db8419711ffe899b026ab37f012fc07cc676f01fb1191e4ef1032b232b9816a0634273ea1a080d9c0daf27410197916fc4838172d0dbf437021b850d040d070342907610d020698034f01ab80d680dc7069d0367c13dd39da18de4edb03f62c11016b63f50492f4ed103d72930881de4855122b338c99a789fe643224b2387ffa266c09ac84d5425713a580f98cdec026303dd99d8621e920e0a2dfa756c3ffd16fc4ebe46dfa5002756c2e690cb8865645ef01910970285e12757019790dca86851162b079414b607b4461ba19393040a7e8200223ed14fc8fff46dfa1b810dc28682068381a140d0206ae03590367c13de0b9644fd213f916ec0540022d01215588690ee11f68fff4647819591b7e86e04370a1a081a0e068505bf01a600d680dc703590367c172cce6445bb011a0242c29f91ffe8b7f029c921005cb429f90cb886ae035a0371c13dc310f143f0400426b2135512de097e03da2e935143e84690234132d00812929841ef0c37025c0110409ac9295138d08fb453f2135909aa84ae04bf0504c0a2489fe429c3552853fa17f8183c07ae671da15500aa00a46029281f310f88a1e910b2236fd0dc28682034281a041b3e2144102c117f10802ce3203f622d6c7e20958944bda1028158f22e223984c942077921542938ce3203f622d6c7ea501a2080088fb453f219711ffc0fff669e2e8f416fc0cbb1d242191082da8b761dfbaedc01b7e86e04371212150d0a068206838343814ee0d3f06db835180d9806d1036a83538909840c142bf030ec0b00059c4ac924c80533e0b1a0204a13165c2c29f90a340520051f814780a380f1e43d721f119bf61f329bf229fe14fe8c1e26f61375d9bd28dda437722a7c154c0ddb06ef01c580e3205065aac0a2e82640236c5e70473a14fecdd746ed21bb91bbe8ddb06ef01bc01bfc0716071b01c640e0810fd10e4a2a6814f6115e447904014922a209d1c2e88bb025d037781c5c283a9b94874c076781e600f38a7529b8a8559075701dc80fbca75208028b9b667d22ae81576055e055f03abc1dcc0fbf05db4db9a67d8fff853f229fd1974cd94428d01480147e051e028e01e250f528f7e43e4230789a0e0adf471fa1c851c8c8ddb03780379c1c0c0718074301c700e7239f10387043f40c5884d6430d019a50a7c055844ffa1c9853fb360519fe100f47432376c1c7e072603971341c15be8ade43c4a3078189c07a94b26322a816ac3eea14fecd3042ff030780f52cc9420779215496ee149c43c4a253c9ade07b0461b811001134a22f15ef08fb453f22e690cb88fff44ef935049a968b5b07dd22df8747a4d3c45cb305b51976064405bb036fd0dc0bb700242a1a081a0e0498053b81b440daa223811f8230e80afc0c3b062b3082d76e6175615bc960c9a710a7e4637814b812bc0caf5f2f2fad84a7c36fe14fe8525052303df991961f220cb88fff45bf0e8f486ac11f915bc8721439121bc00de406fa0380b754823f219711ffea276471fa1c851bb606f00703039580e6c06fa039c8e7c42be812610ac1812390c588c5743d8211310930088f120b018501ede862447dd2339816fc12980982902d0172c86ce43410371c0dd43fb9109c065e853fa33fc201e8e8646ed838fc0e4c072e056fa2b79189c0b5f2c9905ba24c7047e453f232e99982851a0290028fc0a3c051c26613332d0b6a0b6f075b83bbc09140f1743e021f2508028a7f45cda253c91d21432248507db8248a94fe21503284c1c2c870c4264924711bb606f0056381be8104e889a446d815e40c58862a454f817e4ace521f09990076683c10401423f2307883c0889f0228464183a74c6382c64c7a9261103be5bbc27bc27f41a050d088686434101a141a1c06c903728363e0eb423ed0cb88fff5056019d8566c121608008a7e45cd2197149d4865e46dfa1b810c8a053903410341c0d5c06b4036301b440d9409ee028824a300baa8a1f442302f980812989d83f30b9a4340a1a111a1e8682034281a201b7e06e5036a11768657c18d00c6c225005cd219711ffe8634031b019790baa85c1061d862745cb429fd0a48919e982685fe060f040bd0c120604039821cc50e648e6746ed837780de00de7037c037f80e4c0e57039f01c101bcc22ba262c03d5a470c32b9195e8646031b4b818b4585a34195c8caf4b3f218d10fb4930881de485525bb8527198644c44262781d993d9c100508fca9d4444f811400ee88b5b28810401455f82b1c7d1c2c9a11f68a7e432e23ffd747a0b7e20b6a2e591b7e8b7602dd01a08090a865e4375029dc19cc06448f050401423f229f914fe8cba47ffa16d40b6c0b6e05b783bbc198c0f1744a78949c1134844c43d8a10f813be082744470215c0f70cc1403f4b1fbc16fc48c6453b484885ad965a8200a11f98edccc0d4437021be37d411f91974cb2225e1a16d40b6c0b6e05b783bbc1eaca4c220779215496ee0f17447da29f914fe8b9a432e23ffd129e48e703d8a277c97a407e95d1e82df8172c8b7602dd012150cbc8a7703220edc090903bf7432b21a141b7e86e2469f8375c0d040d0e0677235180da20d4e02c0030ec3fcc05d549900a67c096004c5133f040162fca2d6c1c7e872146ed81bc01bb40e56037d022690898843e0413a215ca1ac50e896a84b78447312ef40ed517ca498440ef242a92ed049e2877445ad8c49d26b04bf611f68a7e432e23ffd747a173b42e282dd80b740485432f229dc0c883bf74342834fc1b6e0dd706772100114fc8b9a47ff1213018763b7002c0015f80cac932014cf836fd0dc086e24204a1a081a0e0d0e06a301b4421ba86d506a7013143fcc05d5458d02598133e8bcf44ef8c2f85cd321100baa86d146d321a080d0a0dbf0372c16da5b6c5f289a205a2c29548694434101b441b8e1fe6208685a34b3f4100508fc8a7e453fa227c08a2076a43b32930881de410209a203b6949c0968b0a552277c0d288ed643410588814ce06d1028327f99084429f914fe855425a4214948be4876a43b329308268824e044efcae0a59f45f2847da29f90cb8c0ef1d1aa12150d0a06e50374928f847da29f914fe876a476d303bc18de4102114021d990d0a0a46035e01db930740ed644ef8257861febeeb429c014e43fcc8485494c01164816503da2caa1b460802847e453f229fd17348fff42e20266c9478889f02280114408a40917040b01034090c04880a1d1238094ac4ad642aa01554149c0524029101d991db4876e4637822bc95c885e0030c02b18435216390316215c50e70873946ef01bc01cbc0734072d016c5165e0ae602bd258a80b700bda4c1d103d8095c0ed642eaa14b8191c246b13fd0b9b45dfa2f6c95be183a1dad0a7e45cd214b88bde8682036301b441b8e49b80bab0b9b426aa1359095c4aa26065825d8177e8bfa05fb017f00ae0cabf053fa18a918ae8aa60807a3a191bb60716073b85360283439bd0e708739473b2376c1bbc06f006f381bd81cac0e5f071701cf01cb40df707ffa17108c8205b142d2a29fd19748fff42e202e1d08900cbe02262190206642e6d1db48c6f253532a28177e8bfa04c782fd815be8aef02bc018a91cde873846ed837781c3c0e0f03890397809b204be504d84e2853f229fd1ffe85c402f00186009720ed64297129e51bbc073803162865919fe0ddb03970b7b87ffa17101cbc0b7b6320819a80ecc88af04ff21ac50d6486820683889400dc0195a94cc960d46ed8584c8ebd296d1bb60e86080785d290e708dde07078393886b048e7097d0b9b470701c981cde43588b5f0a7f465d21cc10e62873246ed837780de006f80737837b80e14071903a20403c4870b9f1124b0315d089006790310811310aa804d54517099a823f232e9940e8b6f0a1d1238083f64a31439921bc00e482b9a14feca232516215542c1d2886173684d5426b22b993e1e163945dfa2bb817f42b7e14fe85243e230e0e0737856dc2e94ca1b24f29cc98200a2e6d158c0ac705dfa209d097c04ca09a90b9b4393239391c9e8ddb06ef01bc00e600e17039001ce00e1127b208fc8b9b465d307810b6a05b605b70243c09140660247381ec5921449dc4393239391c9e8ddb06ef01bc00e6006f9070b81c800e70070824f20135509acbf180f87812f9177e8ac724778adf853fa15500aaa0524022622269430e843e495d0400453f229fd1734c96d078bb26b90a48052203e021f2518de052e0457917bd0d0406c603688371c937005d54647019590dc086e246e32552d1a0e0d0e034401ac81a340d2f04ff211d912ce96fe096809fe43592359d1a0e068803700365c195ec1d60cad0a7f64cb2376c0df00e16071f839bc09aa84d664cca5439155e062c64cf02b7d3b890d5608028ac702bc8209d10ac4cbe14fec912455791d78200a29fd17368fff42e2039580e60491c456302b1c177ec2200413a15b04a028570438621c350de006f2037d01ce41cb605b164bb215e41134932f4557810a818ae85f90b4b0401453fa2e6d0c58862a4557817e40898842a0b4b04004200a29f914fe8b9b47ffa2398129e0a4e211d054380fd2c91246ed81c5092388abf056302b1c177e882745ed810844a0284ca070ba1c310e1a8b7e06ef01bc00de40dfa071701cf00df407390380819000898889a4221010a8111c043902bc811e50f70862c43152229808c284ee054f82a98187405f90ace01f2509f20a6f06478141561ac04ae0204b249165b8c832468d321111a1c06e2816b0fff441ba1a250d1486820683859411b3ceb3208028b9b42bd22bd90c30043e05dfb0880104e856c15bf06f8070703858113484d5426b2fc60913849e608028a7f45cda37690ddc8de646ed837781bce06f8070b01c981bdc0e6724790475d09aa84d6455790d6008988bbf442b0263c224429fd0aaa052487c90a7f45cda2fe80bf411ce42aa8c578220088c1293c29fd08802527500e23939155e57ee0ed4a7521c2c93d2660f37ba0f01040145cda135909aa885a05fd02efd15b49f0f4a72871e870b2811438642e6d60908ddb070b013598b08135612bcfbae17368bbe7ce10a37051dc1bc853f219711ffebbf61dfbae910195c865e434282e590a620d1e03540355dddfc30dc0880089a437c2376c1c8e0ae68f77040145cda255c0958095a04ad81e964505027491429fe64368a1b510d040688034a0343dd07d226644ec205c0bb20bb78eb113444b71040145cda20e89d5c1a050d088d0f434101a140d100dbf037281b5205bc25d80c14578208028b9b47ff0255c0958095b03b403cec0f4007a243d28205c176e475843ca32194134c940a0a2d0401423f23ff8103e04100437021bc0918091a03af03afd1d8c47d20e9d0b9a4657a36fd0dc08682068381b440dd005d5430a8cde8200a29fd1736895702560256812b60768040b81764176e475842910794853fa1eb90a441f320d9c8d9f434101a140da20dc703708e8d53fcd04360cb8ba3d032f2191077ee868506ebbe5ca040902f85cd23ff80baa94830c030b9a47ff018058fb285ee06cda33b90d0a375e1b8e86e443410341c1b5e0d9a8fb3040045cd23ffd8fde0cae46dfa1b810dc28682068381a140d30069e06a301ab00da20dae06e3834e80d420d56036a836d81b3e480805cb283dc16fe05c00a02b1f9d43b6a20a498281090108e05ce0493217d908b204e6025b41dd8200223ed14fc8b9a47ffa171416ec05ba10302121543b6a1b44b2ba21180a740468030f01025098809cf42eaa20b8105e09b6031b0bcf87ffa19100c8c47e745bb016e843b6224c75130b9a432e25fa181680dbf43702876d0baa86820683818d81b8e06e811de065e85cd23ff80c02ba8905ef819591636167242e8bd5614fc8b9b465d31e690c220612077b0ac588f5e0f1a4290118340f588c1e0a7d239bd1cec8ddb06f3837681c0c0df74881040146ed038183e588827437ca10f81bbc0e4e15ef0a7f4557895a487ec29fd562c410e053f31e980f84851e2062217f9f4fc29f914fec0c442ff030780f588a3f23bc81fa97de6094f05adbf1d8200a11f914fc8a7f63bea14680a400a3f028f014708f02c783444f811400ed48eda43b7213d4439c8dfe60b42376c0e6086826160a75261ee823614fe87660aa1213d6221c29fd09ec473142ff47729886291590d0a06ce437081a081b8f05b683b00caf46572fc84a4e410051736c5f82398a12a012ae04ac04ad0256c1d340ece03b403cbc0f320f3a079d8205c081c05d905db91d610b131d5e7cb61e4614fc8cba426a238590e188ddb037801bd81c0c0718074301be80e72100f03162315d73e20c37030d01e490cd28ce60623019e41e4c84ee0ac18113121180448428c812600f289305053781531374624631aed040145cdb1c010ab20aba055d82af81d5e0ee607cf83ef81f7e081e065d22b9c0b120adf471fa1c851bb606f00703039581d0c06fa039c8403c0c588c575cf881868187406694623019e01ffe9583022624230088405a507dd22df8172e86ce434101b040d880572160f0401423f31bd910dc086f0246024680b1222ba50ba1fda8200a11f98c70889b044f8114008a20916048b83b3c0ee40eee040b01034090c04882364229fd0b12143a236c3183481de076662fe229180d0a076e5dfba3239d1ac29fd8c1a40ef03b3317f1129e0685023caefdd746a8dfe43230376c0ee8873005ad92fd853fa1da915ce0b0f23612293a320c100114fc8a7f432e2c9790b182446121810d348ca8128c2351a15500a4805220c1d03b690edc8ed65c45231bc115e45414297117bd08ec882f03410231c22b48cbb24550a7f47ffa17104a34312511fda52710d9c8682036081b101b8e06ea02b9119dd153e0aa60557833fc201e983a0abf011311d0c8e8743a221d151bb60dde037801bc81c1c0e16039301cb81bdc073203928135916f60448457310d60819653361974b307026ab199d1bb60e6f08eba315d0e62a43846ef019e419de070a038c828b89ccc10011c8e07300743042dd0e708dde072703978256a41fa0204a1058105e0b2646378fee41db4c0cb1daf310c4fbfa91590d0a06ce46cf2366c1b4c06d8037081a081a0e0d1f034c01b040d880dc70374015ca0fbc1624439e8dfe43802376c0de00730074301ce4a26411f91974c617452b814b01dbc079607cf01f480b12462c22ec87a8853fb18341e1ec0ef22fe21a144500bbf75d1aa31bc190c0646064703ded0fa08f8e4292917e511bc0a2e4a048e3fa2f9216c80eec079c03ef117e81eac858a230503c5d498440ef12183c06853fa253c81de45fc43428efdd746a8646064701fa50f92c5f945ad84142063c3ffd1b3e80aa1337110e16b6c47e10cc0e8f074b83a980eac075a20ef0a7f86ef81c14f9641a500d620dbf023b227ed142e195a1ffe8d7f036201b7082c2056a12e5217042c143ff811360ede03bb01de41dee8efb83c1410d4965047e453f232e91ffec443448d8295814ae052c052d01e581f3c07d403ec824380cc20cc720cf233e81ffe85a80653816248afc8dda46efa37991bb606f006f381be01c1c0e16071f81c980e58072e073781c901cce21a022d6c5aea2ce0bbf82c645a7853f214680a3c051c07bdb02f87c7429fd1736c591456302b1c177ec59921f22155409ac84d5425f22fd8186e18aa14fe8b9b42920745909aa8aaf05fb07c68315429fd17368fff42e202b7d0ae2c58302d8a2938890404d6426aa3ded17f44d5a17368ad605dfa2b980c30593214fe8c1e22b0214680aaa0a4e0292014881e1e8f7b47c72100114fca43021a6822bc18de388a62a0a11d9105e082e1163823381ebe928c029702c9913fcb1261b2f0a7e626703c3d0a40453b420a02b1c8aa4873046ed8385809ac84ba22a08f7b8200b15041ef6a467425d0385d1bbc0e2e0727039780e7805044282a1070117e14d80b0e0afa820029118486008af1c4528fa0204c1005104e8421227783ded8a0a8e16438621c350e1c8ddb037801bc81bce0e26038c01cc00e6c0739072d839188a460adf42b1451a8200a2e6d10ae085a02b6013b0177e8624030c062a820022e6d488c243021a6822bc18de04095c45211d9105e0462228322b18177e84ca028a83e39119c128c83fb162615bf0a7f45cda135909aaa501227aa376c0e600bbf430c07c3d0e4286f0039c818b1155f123e1c1c0711071f87c3c097c8c372bc5412122728919d3b880730456fa376c0df80716073bc4d285cda38591c2e870d46ed837780de4073006fd038b80e68073c072d9134815be962642b602efd0c3094f2158c05620320011802834100514fe8fff42e211198129e150e22522919d88aa0e16470ba1c311bb60dde037801c601c8e0e2e072f01be883380b7b02262209d15cc088e222b894682938c23a03db23e390d9c8d9f43e821a080d0a0c8f06e381ba87f72518e08028f7b62430209d891e8e17438621c350e1c8dde037801bc81bce0dfa037d01c041c8c044c523f810a808c211e608028b9b426b213554a02085605dfa113144f47c3e158e043e2241289e844d429f91734865c47ffa15c516b60c6f03e82c43148acc1c4434281b391b3c8da6037081a081a0e065646e381ba00c880646032f217550b740a5f02f08cde8200a29f90a3c051c07bda3e3929fc3f18470b2385d1bb60dde038c038b8833a84c8046d85158200a919d117c0e17438621c351bbc06f00379038b80df4070102822113111348479441d010a8413c11f914fc8cba47ffac2810b6a05b605b702dbc0f3807de07ef03f9c09140660209ca329c19f410f80a19029f914fe8b9b61ada23980a400b0f057390f410aa805550292014880f8087c961f210fcc8824872647272376c1bbc0730039001ce015be8c574316217e8878c15e915ec8c37030c110111c2c870d43872376c0de40de703980396c1c8d0e9e08028b9b421f0209d87f20bbf43982376c0df00e0e1257044c8265015b009a88adf425f28a8039041971157e243021a6831bc115e047644670231c2518115a4593232ec0d9286822455040145cda37691bcc973946ed8379c186e06180707038581c7e0e6f073382efd18ae8bf602fd0135143542b7e08028b9a45cda3ffd0b8830d8189e0c4944a3423ce21bc10e691c2c8e174386a1c391bb60dde03790379c0e600e4e072d83918874e8abf02b102b18158e0bbf4413a8fed17b6056c02eaa15c16c22063602d8a2c99165e4a3208028b9b47ffa17100af48adf42b8a1860177e8ad602b6016c56216209e09aa84004200a90c047f6949c4367236791b3e8682068381a146c220d1f034c01b040d8806cc06e381ba80dd006e1023b215c8108c41f70204a4a300828082f0413a2c99131c3fb90f710b9b47ffa17101bb486ee46f32376c1bbc0de7070b038fc0e4c072c037f0395c1cce04d6426ab0d60177ea5010264817f017f40470056fa15c10b4a05620b630a7f478ba293a1a542e6d0c3005ec0af50401470701c980af48af6461b81860107412fa1ffe86c658820d8e8200a29f914fe8b9a457382c3c8410423a03f4ac43148ac86850367236791abc0d66035b035f81b2c0d9b06d301b600dc20682068381a600d820dc7037501ba00ae442816156017550bc00636217fa2b3c0b300b36205aa19550a820544028f01470854085e103e021f25099221382090902f92ca08adf470b21c3118740ac706ed81bc01bb406f5039c8209d0c548c57446d8216d186e0a9f022104ba82e921ee214fc8a7f432e23ffd852642cf42a0815100a3c051c215021f010f9284c9205f238591c2e870c46ed837780de00e2e039e01ce40c8042da032f2191016fe0cee461d018a918ae8c37054f85d24187e1ee214fe8fff42dd02c9d19bc88a6030a018540c5887b145531618853f229fd17348b9b432e305b50cac85e105e381664191e064404f781f250cbcc179109c21f0114b60531205f253f80f628e16438622efd186e096f06ed81bc02bbc95c146ed01be8155e8aee17348b9b45ed819188540416d432b217c018de09ee03e0305ce14dc29f91736851e028e01f010f92c0be4a7f0385d177e8dde030c02b1911d42e69163c0b1a2145817550c8c065542f7119a853f22e690cb885ce05e3017902fd0865542a201910a724100114fc8b9a47ffb09b9157e42702105a18d00b740592420d015850b9c0bc602f208bb8bf442b3c849c2b7e14fc8b9a47ffb084984c005d5432302f7c0be40cae432aa15040c68163b2ca10a7e453fa19710c6c42160593216410cbc88a6101081910816a8b3b428f0147008c407c060b487c9853f22e691ffc0e3f4723304841bb60de703e0237680e60070e028f1071109ac84d545ef8180583a41f0b0f930401453fa2e6d16b6311f471fa1c810e448e4646ed837780de40de706ed01cc01c9c070103870135909aa927942f5108818212841e0557c10c8200a2e6d1c7e8e4646ed8379c1bb4073003870c390413c3ffd0b7405cc48b32071832e23ffd48ac86ce43410371c49f2065c432f2191086ec2d7c161e12ec42b1248c853fa93fc0fb88b5b08ba22abc7e46403e624a2c9a105e2c9a297ca76280e0100208008416669308fb453f22e691ffe8b7e20b6a945183a805ba0e60817550bc22138502881500090ab557422231f2853f231bc0a5c06564647a2c5853fa90f849ba8bd60cb88ffe04dda137119b6185a1b7ea04e0dc341d24647928c85cd217ba0e542e690cb88fff605aa18d8178c06450869859085cd22f7817be0656431a117b831b41039228a1a140dc20cae5d458caf85cba173116ec4bba08028a7f45cda32e96f74895702560256c1e5e0f3b03d001e940f288f2743c8a13d40c1c09a7470b2385d1bb60dde038c03a181c5c41a00334a14f9194429fd0a6a85526f743ede104e84ba3b9d0a7f479783cec0f4007a507a721e09564605b00306813d9d18c3ff81fee07fc075f01df00f440fae07e303f1c0fe20fef07fd23c6d1f0c85b015e33e6f87ff415e87ff012a00f42b7ba0f4d08fb424c88d6853f2197118de065644fd21911f3dc29f90cb88c8f032b2287d0c68c43e0cb88caf4657218d1276487391bfc870146ed81bc80e60070d812925c517350b9a42f702f7c58343cb80facb7ba1f6d040147ff0207c7cfa3afe16b705526f741fd66f743fee14fe8a4e812137ba0ff50a7f47ff01ff01fde0f864292c09082ac238d91bb60730118432dd823f229f914fe8ffe07ffa24580ef8877443400dee972928947029407669bdd07f68200a29fd17368ffe04ab812b012b40e9a079781e800f4487a502ec83cd91e9cab2303c8a293dd03410051bb407350413a13285fdc38fd1c8c8ddb06f3837680e60070e7e310401471fa1c851c8c8ddb03780379c1bb40e06037d01c382b06541a0aaadc322a28197214fe8a4e05ad88fa8390a39190de00de7039c81c388fcc18d1128496992688868143422343d0d0406850344036fc0dca06d40ff340ce8368a369d0d040d0e03648363c2518164a811019720de0423208028a7e45cda255c0958095a04ad83cbc0f4a081702ec82edc1e6c8b5b206801e45147e3e5b48c021a691a6e868503440369877eea28046e70321874bae9fe13360c1e73d50cae52d40caf82a9050685cda135909aa897628410a7f4523409591618d5a853fa253c0b14809e0cb8865e432223f08200a135509acc0b84264012e88014c12c5cdc32b94b7c32be4b922e6a1b4c90108161409d0ff3223ed14fc865c47ffa1b451b4c8682034281b381b7e06e505cb2170016fe0485432f214c80c683e7a0cad069a469ba1a140d100da611402efdd1b9c96fa11bc11f2173691ce582484d685ad8507c27ec4081053fa253c563a3f521f91c07c834d234dd0d0a068811402efdd1b9d01860e6492166f79058a42850401441d097a853fa3ff880f0c0690fad0a7f47ff101d180d23fde14fe8ffe2037b01a43f8410898e9429fd1ffc406b60348fee853fb018109ecfa4608028589044d2fd407de6043e1887047c8a893a35853fa3ff81d7c0ef703d083f187efa89db0557015380aa230b0427a013c013cc07ba47b3301346f7c3fea14fc8fff467d028fc805c84fa0297016a011f68a7e432e23ff87e660c6f114021a140d3406bc03728c3fd62000a76029d03e590cbc8485446f019a8123c047c4865a56c87ff03e197e3abf1706ff237fd1bb60dde038481c500e300e470394039581c9c0e5e020022e691ffc10f81ffca46010d30869a469ba1a080d0a0688035201a101b4c224551402efdd1b9c1fe606330321874ba0f96446f0146112fc099f4257012c0105c0a0f42eaa102508b80bdb0210a10687ffafe6d0b0c3f8c058b82c38492e85fe107122b987fd6846e046d04579fc543ff87fbe86e55dfb21a14190c3a3542d222f6c191c0ad70aab8f9687ff0ff4d0d040dbf0657293a8190c0f9642d22146115ae0ad6132f0400453f22e690cb88d7f036081b180da206ea02b904a307f720caf5fd7a15000a620530110526ea80cbca43b42220932d187e311d442325c5853f22e690cb88636031a017550cbca250061f029d988ec29f90cb88fff4657a8a010dc0a1b450dd21a141a0e0b76053b01ba40d940590432f22afc0cd40cde430a164c85cd2fa40293886ce46cfae9110d040685036088a01746a8572031a017c417ce45ee117c25814b210a7e47ff0118811bc0f96427c825fc14de050454cf212b80d0406a4133f0a7e47ff03ffd7eda899b1f9283fe919f43e9a428e0fdc01f0cbf177e310fff5fa4a16a1f99c3ff81eb4bf27453f23ffd19f40a3f087c3f6282eaa19791876c4761ffc3f5e5f998fd747c34fd6d7e3a85887de70ffe07c32fc410b103f50044d2fa2910fc087b7e3306f84908a90586ed24fb91bb6046e046d01be01bfcf9e214fe8ffe027a0fc941ff4bf1052d2057097252942e025c037690ddc93ee46ed8377808dc08da037c037b844f0887e45ff0a7e47ff02a5c0a901180434d21a141b4c3f291f768f5a87ff091d81ff4a1666f7d21661c8f2468874324c348a7418d80c6806ce43412250847d211f108b808bb02372b1f92d2246786ed24fb91bb6046e046d037f822bc23ea14fc8ffe07ffa13e87dca3eea07b32fbc41eb489df04af016a014fe8ffe02c40c1107de63efa452303e597dd685fe70fb0ffe1bde011f125f088de02ff0fbac7cb437f9408a1c0214fe8a4e0a1e0def04b48058825f13eb648ef058a127987cf52f021f3b205f0400447da29f917368ffe07ffa2ebc0ff887b442970162442883ea203d72277c12bc05a806378930845008685034d034ec1a7e06ba035e0367c0dca30ff5008a82b0090a8b76022c898c5172c89fe421d017040d6286b24204a1a081a0e23bb036881a952c8c100142c8a17306dfa1b810dc2899f43410341c0d0a084703408353c0d5c0dc706ab01ac80d780409420b3920853fa29382878fa7618de168e29390c1e02b8abe70ae143ff87d220f5a47cb2969011bc15c2426aa4fb8f85c1629f41c3ffd0b50e966104e88a6023714409bdd0ff6853fa253c08f88dfe43802376c0de09e6614fe894f127984fd86f78102f262d37ba0ec9058c72370a5f0cbd0fff42dd3e6e8200a11f914fe894f047d222690838049444f137ba0ffd391d7237040045cd23ffd1af606c903670373c48ac8b96466f216640b208592420d017900ae8158613f4a46a195f0c3f19dd3e5902c53e42853f229fd1ffe8cf6067d02a1c151c0549054b03d392768060d1f228e8c50a500a47029301e090f28b9271e4f05b003c124d1119cc29f914febdf0454f82a980aaa0aaf1591a1a00201e867e067f855f8147e0e864743a1d191bb60dde06f381bf01bfc0716073b81c640e7c07051efe82e697c2a07825e1ba32180a2c07944322832387b223d971e9b2175518ce22704657a53889a2423ed08fc8fff5efb03cd90ca20b7e028b01e51191e3a441dfba2e590d0a069a035e0113124c2048e424c0223c090a8f2642493100853f2277c13bc07924793289250c4a890e08fcbdf103200141416b6e6860b58441614fcbdea451f828f81e9cbdd10f050a7e453faf7341e9cbdd103c12183475203a31429303c9d4d3007925c8fa277c12bc13444340a1a190d040d0e034a01ac41aec0d5f61fb0a7f4294018340b60e8c614fe865c46538f4890aa80a9b02a80f53d1976066a1ec0af6e00f0485250793a18d44500868503540355c0d78f58614fcbdaf44ef827780f248f2652f12376c0e22562614febd911ecb8f67d26888681434221a080d0a0dbf0372832bd4b503a5d0793a14843ca429fd1734a5e4113803c9d0baa8521064707948368a1b510d040688068784d11074c7f9917fc06d1436921b510d040d07034401a500dbc0d0f09a2096c011dc8c974463bc46847da29fd1ffeba441dfba1a140d3406a806ab81af00dd23d6103c12f060172c8b7e02e10121578668682034a036fc0cac8cae431a87f991e4e86d4429081a200f288d0f78710a7e453fa1494148c0f2743ca28948763c0a5f03c92c40012bc0f2644d78978909b88ddb021ca07d853f229fd0cb8bd3c1dfb0efdd0cbc8685034d01af0782a07824292829181e4e879451290ec780a72e71614fcbd3503c12f4d913be22520f2524c27a4d0a7f432e21494148c0f2743ca219140cbc8dc74372a1a080d0a0dbf06d307f990b242e6979b213440ff33d1685cd2f0140f04bc3746430f35879b21fe61e842f4504984134410fb089c02eac29f913be3cf343c921a080d280dbf0657a3198163e08ef5d3da252832e23ffd77e03cea5e79a1a080d2806ce05cb219d04b88865e437221b951a0e0685036f01a10268821f611470c97832e21a041b8e1344032f297900c8a0f275e4207949e72a1a080d02225049a22270832e23ffd0d4806ce06df82e590ce8065e4372a1a140d08134448fd0da6434281a69e06423ed14fc865c47ffa32ec79528cd7033702de845008685034d01af0090abcb90657a17f83fcca6980368a1b510f24868203440277c0d280d0f02a624d111e0c23ed14fc8dbf46e321a080d100681069784d1011dc954f12ae012681e4e87945e42054c85cd2f1dd0d040681034c01b441b760dc709a207f984bc825390793af24c195e86e252ae034380f288c9746a70f211027c23ed17348fff46330319c74ba05d543ca217d07908259c0df60f1e811dc9235172d0a7e453fa277c13bc079247932299c14f42c095c9a958392ce055dd78a823be14fc8b9a432e23ffd0d280d760367036fc172c8b7e02e10f118195e8c660336018d418ce0f275e28817552d0a8c8e09a2210b874f607944683289481a0e079246938277c11ac054c423b229b8114c3c340a2d040046d321b510d0a0688034d0343c268820700a9fa48f0477423ed3fcc8bfe0369236990da88d07034281a200dbc069a06878325d090a9344451d3bf7434281a69e0ac894c5074100117348681069301b4426881fe612f2032b90dc086e246e3295701a0e0d0e034401a841a9c0d2f0477a23b911ac884e02682556918ce05e540a3065c466b8f04832b4f0303fcc0cae46dfa37190d0406880340834bde0341b450da88682034401a501a1e134429550a7f5dad0e91077ec3bf7434281a681a7e0dd71008a253c773c3bec431a3bb686d33a3f86e3a1b950d04068506df83699d1f419711ffe8b7e1d241b67853f229fd1734865c47ffa8a010cac868506dfa34780d340d3f03540355c0d7406bc06cf81b940dd20dd70341080450da20dae058707f98763c094f112901e49776c8cbb029881531777e0cde45cb2185415f605c2057f817550bec84c104c3053c832e23ffd0b8a0cda05bd088a0135e04de50000876847da29f90cb88fff432f21704172c8b760242a126014ee3a640677211f10b00046240c10a7e424c029dc74c80cee423e215f808c42cfa11f68a7e453fa2e690cb88fff45ad83cd916fc3a3d1dae0197974968b7604a7889480f24bb701140219590d0a0dbf437021a681bae245143410341c090a86cc036881b5409300a770ff3088e019dc8c3a061d815f818ac85d542ce2185009600b1a179f0636058d8eda90d0a0d9b0a813a35847da29f91734869a06eb89145090a8a770677230ec0afc05d542ce29400369418d076963ffe14fc8a7f47ffa321876220f2744a788948763c079244af014b8768ebb19431a88a010d0a0d9f05adbacd847da29f90cb88fff5d97a18d445008685034d01aa01aae06bc06cf81ba4759430ff479b22df8172c8cda05bd026e9090a853a135f0a7e453fa1971129e225203c9214b876422280434281af00dca054c433a865e86370ea1475123cda14fc8a7f44ef81e49129e894a762c86850637a280832e21b940cbc864405ad8f36853f229fd0cb8bae144ef827780f248f2644a78299c206cbaf54378038bc0e340e7a0282a141118cc0595023c08a010c808a2f0342819a80f2886e5281d047e481b2aa680de007000717839e808f888fa4282a22f829b004e04388a1c491bb60dde0703038dc2794123a1ffebaac5d6c22d6c1e6c863402dd02df845428a020c680a7f47ffa8a010d0a069a035e0367c0dd2094f1d6503cd916fc05ba172d08fb453f219711ffeba7e1bc781e51191c3ac04337379d847da29f917348fff45cb21708090aa0514299018500a98862c4286817f8195ea17306dfa267d0d0405e527b93a93079b22d6c14fe865c5d4f88a010d0a06e5032f219140f28894f74fd0a7f432a018d844a0868204a7836fc74fc07944647093a93810e8d60cb886441d1e865e82d802d680f048f365ade34cb8637018d41734865c432301910e05c32180ca823ec4341036fc42c80794446f028bd282811f214fe855202aa0560d129e0e0643c12376c268887160340a1a111a1e8505034101a140d100f2746df81b940da81fe612d40cae823f237f90e008ddb0378038180df488c61734ba580cb90ffe1d190ebe82dcba568647019152dd43ffd0b9886ce46cfa1a080d0a06d1037087f9928ac1ab80d68d1aa0cb8ba3d032f23ffd0c880b7f05cb21b391b3e8682034281b440dc21fe6195d0dc74372a1a080d0a0dbf06d30e8d53fcc869e17348da6125922809bdd0ec7853f23ffd194e058a1cec8e810744e8e9703a4a251dbdd429f91ffeb9c24200a29f917368fff42540255c0958095a074d03b380ed00f2e03cc83ce81e7e07a402ec81e09740c09471d070f3689a2255f853f2e7e8134e0791534c01e4913be35bc5c110b2f02c6399f8200a2e6d73d8228b474d01da0102e040e05db8de2dcfac1c310e1a86f003790e7c53a34e71872d40cb65ce5032e90e720744062ba78dc3164100573a82e6e08fc879144d3a94891c2c870c4386a376c0de006f2070301be80e02044c444d211f1092841d673a439c44200a2e6d45168aba055db0048200a3ffd1d340768040b87fa00f04b9c653fb06f0071f01c8415b415c2727ce70261fe1e4a14fc8fff5bdd2251d6a3429fd1974858a04a78e6c00ae2b78f1cb5018b1196c861a02bc8326811348669489586f8823f238fd0e40872143912376c1bbc06f0037903a181bf406fa038081d0427fa089a5c0188fa853f23ffd0f04894702d48183416b4395b04d381e45147c058a1cc8a277d34cce58d26888681468321a110d0cb0b443410341c0d0a0d0e06bb01b240d9c0d3e035a81a680dca0d5f06c7849682518269803c92e5d91cfc9cd472d508fb465ba32d918cc0c8609af280d4090aa0ac04638144161fe27ba0e808741437801bc80df40739039129b3853fa8fe0723e27b003c923c9d14ce0c374d1d0cba470b2385d0e18870d46ed837780de006f2074301cf00e720741065ba4ff40c848cdf02c5062c8200a29f91ffe841102090dee9128e076642d7290083e703ef88c04de6c220a2458473f21d091bb60de7070301c09bcf432e91c0c8e074382a376c1bbc0de703888389c0e8c04e04e4c142f853fa13c9c90c29f9150e0a8e054b04ed026888e72252413566f8229fa621229fa70d22e6e270e921852950a7f47ff03ffd70dc0f1b42d48e35913b6054e05538e36571b8b8da4340a34190d088682068381a140d9c0d5a036f01a680dca125a1858229f914fe8ffe051f0d6f05294860607eb2279809e00731439923d990f748dde0378039b81d1c0744047da29f91734865c47ffa311c25be0b9642dd02dd80cbc8485453b030fc088830d6482584b8c275429fd1ffce05a2688c2c214fcb0b0451f3883853f229fd1ffc388c428d01550149e0a47029303d691f2c8f8644578e2610b0c38b911fc09ec113be09de1a6583d990f748fd65c4c840d90de00ddf0390a497847da3ffd3ac0885e0340a1a110d0cb5bc034101a141a1c0d1b034a01a700d5406b106bb01b240d3406a803728363c08ec925a09460231c6238048545bb098c50b22857510ef389552952430185a07581c4541cc10e648e6746ed81bc01bce06f8038203799b85ce21826cee21e14fc88af051d88ef82c43062853f228f870f60ffe1c382161870fc37321fad2486124ba400497c4a5290e6087324733a376c0de00de7037c01c101bcc370b185a04d111fdc29fd0a50384d04a78e19dc2e43038182e2efe5294873043992399d1bb606f006f381be00e080de602c41f2c9c2d21620ecece1610b10767a196c94c042c40c110ed0c76786afc8cb64ed0a39191bce070e6db90a7f44ed815586f7c0ffe07ffa3f59169c3817188621a140d4c06b618582162014fc8a7f47ff0dfe808f8846204f3013c01ecc87ba5c12217f8529487324733aa51c0de00de707c321c101bcc0a3a04af09ed8133e897f1f2d0a7e47ff080083b3c16020ece8981c196c8f9651818321814de097f0a250586702730b05704027987b34dfe811f4847c4200adfbd0814042a046b811f970048ddb037c01bf06fb4844a54a381250230c11f91c0c073002472a5280928118b513c844a86ff21c050e048ddb03790379c0e60072203a10a52860bcd5fa0802847e5beca376c0df00dfe047d211f16fb4873143992399d1bbc06f006f381bf80e080de60413a9ed80838df0e5294761e0802847e46ed037ec1c0c073007430209d5294357e57cd841544c0e0cb64ed0a1c850e4486f0037901be80e02047c4239212782254c4680a5c095e2aa1297a54a521cc1261a44ea08028a7f45cda1a006e2a8559055d02aec0eac0eaf03b883b980f3007ce07cf83ef81f7e07e103f101f981f9c040c040f01760176c3751027b01629bca450b423f4153116f4510e14fe8a9e02a9043f5464e07054a222458853faddec0f52860e0527b74a839ca88e10de008da61650a7f465d22a780aa410fd5193838190e0a8cb6465ba376c1bce0e6f03a3018b13b64315e14fe860d1baf215500a50052603c4a3df96ee085a605ad3758853f215b90e4286f0037d01ce40c5886140afa01ec113be052e04af0b8212688889a4340a10e51f3cdd6c0f1285b0600930045baa816981f74b0b41218358185ad300482262498420ea11f20b0c0a7f43068dd080f528a4f027a889d95ff28e3f4390a376c0de00e060ac19024853fa266c6e7607894294016c009ecc01214fc8a7f451f013d86e60300442d302d681f74b5bc11fc34cb853fa2a6c148e052603e423df944ec8a7e471fa1c851bb606f00384838780e7204cc0316257d009b007b0430d0277c0a5c25e2170423dbd479e4d1217368cba5b85218440c240cce066781d781decb4aa42f4315a0b0c7cb208fc8a7f465d218346b6e85b202da82dbc0cd0075a075b81dd81dde079c03e881f781fbc0fe703fa0db681e2e852802d80458008028a7f45cda1628129e1d9e065b277f10e60873146ed837780df00dfe071f81c780898847c42b8210a817ee05a115b504d6585a84d58473029fd1ffe84f602c5016a414fcb6991b51891386d5407e95a6583d593a2c365e0a5887e303efea456434a21a080d30069e03660371c11f68a7f432e23ffd16fc0b9645bb016e8667aa01c1b1a012150cbc8442057f02cf90888064903dc21f2514f404c66bbf0a7e45ad0d9c01eaca01c03d8a277d6c9429f914fe851a05278149847f00f5643e029b5513be9b1e14fcb66e1b3803d59147c13444340a1a110d0c86820342834380d2806aa0358835d80d5006e506af8496814fc8a7f5ade01fa5403807b144ef8d9e1148e052603e4a1f01115ec46a3c560a7e500e0925d0f62ad7804ef8c6383e0429fd149ec6e614fe8b5a03f4ad6f01eac8a4f0e8b0d980616824301b308d8446c6811da6cbc29fa14fcb63d451b828ec0f9287c04fb70491529fc0c574316238590e18870e46ed81bc01bce06fa07230100514fe8b9b430c02efd193c0bf602fd02b7d158e05790413a4cbd1134842a054f159c87ffa80700f62b5de1b088d8d008ecb60545c7b5ca82002100514fe8b9b423101198119c040943e4a1050104e84c808e7238590e18870e46ed81bc01bce0714039801ce41c8c0c57431621860177e8c9e02fd0bced2b388adf427c22a780af2900e08008401445301058115e040943e021084104e84ba0563810f9221c1001080288fb453fa19711ffe8694434aa1a590d040d07034281a600d3c0dc7069d0367c16fc0b9645bb0ccf50b7404854221010880b0031f9032f224dc0812a3f043dc210500c92082743e4a132014f423ea239d08fb47ffa1a051a0c868443410341c0d0a06ce069f01a680dca125a05bf02e5916ec333d4242a1190126ece5211f68a7e47ffa2a1c24b48b8e06e3a37390d040688034a0ce6c1a6e1f4208ed13444340a34190d08b47b61690a7f45cda32e96ada8c5a0318018c40ccc0761076303bec1dfc0f4703ec01f941fcc07f81abb816286afc0f1e55880d5d40cb0865945ad014680aa80a4f0523814980fd887ae43e621f11119c08af1ac7a11d93d4e4d1214fca5ed092d09ec113be09de03da23dd96b06065843a021bc081b42d6869961fb214fc8a3e09a21f7f853fa14a00b6014c0473f2376c1c0cbe6e0b4c0658473f21d011bb606f006ed038180df42b10488131d01ab42226c0e900ede4bcb3564443303a3c1d4c97966ac08eb6077701f492f2cd5710a520ea7076fa5e59aaa21d301d9e07964bcb046c22bd08fb4242a1191091cd2486a9ad54608b2121665ba116002c50a01d92f43ffd11cc354742d302d3c0fa0c4f614feb51643aa01dc01f3c07d403ec81f4147c834cb027b016280f508a4f1a34852c43f181f7f522b21a510d040698034f01ab81b8e08fb453f219711ffe8b7e1a4dac769667a85ba05bb0bb3915fc0580032f212150a8405450b28293990c92058e058d8bcc113de80f26a26876203bf25e582c50d43d1d76077a49e30401423f229f914feb4df1278a114008a20772020681dd147c834cb027b01da9149e34fc451b828ed7aa452c43f181f7f522b21a510d040698034f0371c0dd408fb453f219711ffe8b7e05cb2ccf50b740b760ff88cc1c0b00065e4242a473914ee311d59e2819243b7429fd17368eae03ac2ac4c47c834cb03a72293c457486f8437d237dd43368ddb03780379c0e60070c073b11d3853f228f82d5a14b10fc607dfd48ac8694434aa1a081a0e0698034f035180da20dc7037501a38080088fb453f22e690cb88fff4a6482df8172cb33d42dd02dd815fc0580032f2121514ee311d43240939908880886032481755163404094262825982ccca3f208790fff51f202e590d9c8d9f434101a140d0206984b4b047e465d23ffd65cc858619742239867ec8a56029601d500ee00f9e03ea01f640fa08b4f1a3901ea126888681468321a110d040d07034281b381a7c069a03728496867ae3ffe14fe8fff44cd8293c09ea1d161a3482df9a33427b8288c29f9146e0a3b5e610400453f23ffd686234501a0021a081b8e33b0492d02e591b3e8685034601a5808ec841604578217d5e608847029c299e8200223ed1ffe884604670119011ce2f305a1e21a080d02069806e381025090a925a020a82e594c6296431b3d0400447da3ffd1a2e069c03670217d172c8415092d298c4938c100111f68a7e47ffa16e816ec31da5a0d22118119c046404738bcc1202e84854297020b80d30869a434101a140d620d5e2aa10400432e2d0010d040681034c01a780d5c06cc06e381979667a84220204a105808ec8695468381ac815fc0b3e459d21924163609ef0a042f308200a1a50660a8476421082298115e082747bda12e922fc100508fcb3461278a114008a2077203bd01df8081a0774498f829fd1ffe84f60ff88cc1c67a6076a4e86a1a051a0c868443410341c0d0a06ce069f01a680dca125a05bf0cc05172c8afe667b0a7e453fa3ffd13360a4f08e72135916fc33c503b7228dc119c3390199bb3bc85cda13245e78062c4737a376c1c760730056d10d7853f23ffd674e33b0434101a500d9c047645cb222bc152c331b669108fb47ffa1a601b8e0485492d01154172c93ce08ed08fb47ffa23f866a8339419cda1a081b8e13b8521d849684544c7ca08008fff43670cc15172c8422099ba99f820021a051a0c86826677040047ffa16e00b740b7605c78cdf466de8681468321a110d040d0703428cc151a7c069a03728108999ec2e6d119c046403b724a6109922f3c0673058e443522438057302efd158c15ea080088fb59b1012150d30869943410341c0d28330546cd011d90848cbae0800865c59aa0ccbd0844044402c00cc151dae868202630371c47e0b0f80edd0a7e429d014e01dae84c60edd045508ed040044230239c0b34040944178591876b225bc76d4ac4c457486f846fba376c1bce07300743039d8985c23ed65d43ffe1a0e3305469f010894cfc3ffd1a3e869043410341c0d9c06e4092d0b968200223ed17348fff447f011904246893a4341034fd0d2806ce0342811d9172c8d9b020b0163816748ab6616d0400447da29f9150e0a8e092d24ed01b8e8dce434101a200d28069c069b8121508aa24b1423b21054108c10261c2c93d347fb0400468b81a5063da217e11f68a7e47ffa4d11147c0681468321a110d040d07034281a500d9c0d9a034d01b9424b40b9645bb0121508c8047642c70b3a85bb056590304cb7452eec97a65c48eae03b903e792f2ccb790ec4077e03eca5e58573b2db99328f0f91e20400823f229fd19748fff42c50c98d14ac0a570296029680ea8077003ea01f4109ec22c707afac9941e1e8b4f0200229fd1ffea430185a04d100f508a4f0e8b0c3c465482451522b21a140d9c8d9e434601a081a0e0d1f034c0353c0d8206c4069d035580ae432a618f9026bc640a085f45bf31d2853f213b9944c100114fc8fff467b819f0150e0a8e092d2371d0dc88682068381b381a7c329142e308499426a845547d1040047ffa172925308464049d211d908448f4611f68a7e47ffa2df863d824281228a91590d0a06ce46cf21b411abc0d6606df01a081a0e0688034f01ab00d880dc70375034e81af429d258fc815000a740a6f0975212155e6089ef031c811544fdc29fd0a50bdee22c00a7f592a8c9704514074a03b324f1853fa3ffd11cc05a9185a0c951149ec9461d76c4da3a1a134403a724f18200a11f913362f550f9ea1de8081a048803b321dd1486030b4110f324083410341c0d300d3a5e3b040045cd23ffd16fc251a189e0c7b0485023c01228a2e5d0d0a06ce46cf2366c0dac068206838353c0d8206c4036e034e81aac05721908a271c642e0ed658fc82c1d0b0492ea461f010900baaa22e0204a15800c700615179f15b74220039bd265e8ddb037b0448820023b5d135e32070204ac8141dacb0f60adba91cca15410010844c776080088fb453f21054082c082e12588121508c8047645478151026e4100111f68422022201025090a84154963040042110111508128464020b04768200229f91ffe8cf705438152424b48dc7437221a081a0e06ce069f0172947aa4a6208008b9a42123108853fa1d500ee007a847afa293c161e1d1648e504240b050f0f627b047e453fa32e916b4313f42948295814b40ea603aa03b780ee0079607cf01f480fa807d918afac5b4631a31ab03d4213d58b3c2e6d617e1e2b18b0a13591cfe874149e0037780de40e0f03910beb90bd815c614feb1a607afa279c0b14c58a0b140a7f427b078ac63402bc31e1f0fff49a2216a40d028684434321a080d0a0d0e034a01ac41aec06e506af84968492ead7807bda257987ec29f914fe851a05538293c148e0528029301ea11f1c8f0f47bda10b810bc13444340a1a110b140682034281aa80d620d76035401b9424b422c707afac3fd62388538022a1017853f2276c62d231450f510a7f452781628629c30bf0f158c32d8b0c7a2cadbcc1b927a677f214feb14803d42293c09ea315718a70c2c47afc29f9629c0f5f427701ed90b14306e585f878ad86d4162860dcb0bf0f158376c0e604a4e14fcb14344ed8277c62803d7e14feb10d44f381629163c29fd09ecc4ea161e92aa1b5ea04e0db10a7f54bb214980b18c4d60ef47cf6161e0cba4ff884bf50ae28730521c22b181bb60cbe064d039dc1cfc06420cb113240ecd06881acf06c9436521a081a0e0d9e48c529770e9512fd4800a4978e218fff853f2277c14fc865c42970c3fd12bc310004ff214e4135e065e466b2018829c865e8237082797040f5f8372b0db8567010f857b4277d704421180b088b3e42f894ee834101a140d9c069a4055134d14fd0a7e451d20f8853f214b8147608af11f4854c8324865e861d0cee870b21c311bb606f0039812ba853f22e6d14760a37187023ded1f1c870c4a7f091780de013ad039c9cc292808bbf8200223bd488823ba14fc8a3b051b8c3007bdc1088222c4969228c376c0e608bfa0d8ca3cc1b1d0a7e432e234190d0893b4468381a14151c053106eb01b94b26c39f91cfe874046ed837780de00730070781ce43e2222b60c5912451f1d0e16438621c351bb606f0037901cc00e72074140650424081322f817370684500aa4468380047c82c430ac853fa3ff809ec04f41eb50ffe184f83d381f9e07f603b203d791ff48fb707fb01e000ffc0c1e4bcb0a7f47ff04d9c608407fc075f81df00f440fae07e381fc41fde0f5a45278c1f119ec0aae0557885991d0c874446ed81bc01c2c0ddf03990c2050b4c05b0183c8f1b87ff03ffd2c040f1b42d4b079853fa13d1831c2b1921e429f91ffc04d6426aa919c45fc1f0b07c323e59480c23d00f750401470b038fc3b0e84d6426aa15c50ae08e67441f82168915cc174408e21821822032dd3b4232da14fc8b9b47ff0169816b405b007eb23c6d47c82182180b228ec146e0f8647cb2c1211bb60e16026b2135512ec90f21bb40e060f9628ff9233c38fd408a1c8608028a7e453fa2e6d19748680180aa255c0958095b079783cec0f4007a503c8a13d4149e09a7470b21c310e1a8ddb037801bc80e300e86039c81d040c588c57430d019a519de0679065b214580b4c0b5a02d801e511e6c8782451b88f902962bafa08028a7f45cdabeed1d5e0ee607cf83efc0fc40fce0206020780bb00bb603d4a13d4149ebfe61974856e471fa1c850e448ddb037801bc81d0c073903a09db6913b238fd0e4087214391239191bb60dde037801bc81bce0dfb070301c240e300e7b0743037e81c1e0e2e038e01ce40e02074103870315d239c84d6425f2bf5d0b6010fd047d2281ca60432e95f9406694677819e427328cb6432ca2d680a020502051724f28238c11f914fe8cba465f014d418f421c4465ba2d6816bc0ca645138145043a49f2d0ab10a7f45cda32e95f548611030903338199e075e077b01eb10c5084f542f5040142b8215c53b8886aa14fe8b9b465d2be690c6006310332819981d8c0efe03d7213d4149e26dc43890ac7097d10fd50232f6317caa29fd0a500a4f1e0d0a7f45cda32e95efc8668075b83bbc0cc00cc607ab23c5d09ea05b014d8278ac45da1e8b0316218605ef48ddb039808b30efe4bda85ee68f0f42d82bc3870b038fc1cee0e7e02b8253013b88190a14fe84f614ec05e043b7e85b0078321d98443c9ece08fc8a7f424601d290e9c85b0027a9dbf823f229f914fe88e61770a146814760a37178e0bd505e6e848c03a7213d4443c8aea0802847e453fa227c08a00451048b01da90edc8eda427a829fd1974af3b0e648bcf00c588e6f504aa376c15340535038c091e0334c186108843278099204d54a050a2f853fa13d85e6207a83e7b06f8038222519278a11f919748a56052b814b01ef68f8e45cda745829fc1f6e08eba18b11bb6071809d682efd0bd005ea2bc124b1090b0a7f465d219a01d6e0eef066303d590f8087c9427a8bc3116b40c9f0f15832d926aa1d0608028a7f45cda91783a2c12454a7f07db81c2c870c43872861d18ae8ddb03780379c1c760736037d039185dd60bbf464f017e809920adf4563815e4104e8896444d210a8153c146208028a7f45cda17580bd20adf456d2189110b4085747cd0a7f47ffabb391d6e0eef07ab213d4149e05a911fc052c45da68b5a175f07e98f158baf80fd2ae2516bc87c0823f229fd5d82891603b5213d4149e249011fc052c45d7c077445ad1dbf97058ba205d2093c6080088fb453f22e690cb88fff4fc6091593eaa1f7f434a21a550d2c8682068381a140d30069e036601b441b8e06d5035e02df8172c85ba05bb01979090a84641056081810a98949702c002bf808129650459d2192016360b1a02eaa12d42b6a89b72ccd0401423f229fd10dc086f03a7213d4443c225a08fc8a7f465d2295c0a58075403d4213d4149e04004200a23ed14fc865c47ffa74583fd02e5145ad01f413f1814b10fbfa91590d288696434101a140d30069e06e381af016fc0b9642dd02dd80cbc84854232082b040c0854c4a4b816000a5c04094b2823ded08280c8603248209d1f1c84c8122f0516847da29f91736865c47ffa52c45c509f8c122b27dfd0d2886964f4581a080d0a062c462ba1a600d3c0dc7035e0186018740b7e05cb216e816ec065e4242a11904158243b02a6259410f6c852e0324818881ef68f8e4a7f0bbf83e82b8945af23dee080088fb453f23ffd0a5c25ed045788a55468a88ef434a21a550d040d07034c01a781a7406be105609081090aa413431d092c508300b0e0ac30fff42d48b7b853fc11f914fc8a7f47ff0266c57ee2de8448d81d500ee00f2f07cf81f541f5c87da07dba3c3d0d000a3e16a703ded0c1a052602c507fa05bda84f653950a7f427b0b1080fa08b5a5af50a7e453fa3ff85b888cf605570ac8c5b9807fc075f81df01f8e07f107f783c6d1ff48a3e10b323a190e88874646ed81bc01bce06f806ef81c1459f67cb214fe868007e781fd80ec80ff603c001ff935fc3ff85b5c0f4e07e781fd80ec80ffa47fb01e000ffc11600fffa40bd0e6087324733a376c0de00de7037c01c101bcc9ec614fead92428d014985b2c0ffe16d183c6d0f04076603a52c6e87ff0b6640ea20eda07c321f081e4e0f7e03e2018352f2c29f90a5c2d434f610ffe03f8a3c5d5a9c1f0214fc8ffe16b723adc1dde0f3b07df83f7c0fe287f4078ba28f85a9c07c043068b5c814fe8fff42d488fe0588407e9427b016283c562497471fa1c891bb606f2039801d0518e4169847f00b5a162107e98200a29f91ffc2d5a4208810481dec077c477f01d99147c2d4e03068924047f00a7f5621013d80b141ffd0ee90ffe07ffab1f45a84ad5402d48f1b87ffab5405a9485a91e350fff42d48f1e853f213e80a5c2d434e8f060d16a283ffd0b52078952ed0fff42d4878284af27ee87ff0b4e81e36878203c483c781e34060d52ed0a7e451f0b4d5150e0a8e29730b9b465d23ff84e882c89168fa2ee817760611030903fbd0c1a058a0314239bd1cec8ddb06f3837681c0c0df7158b1f2c853fa2e691ffc2ceb03fe01e881f8e0f86567e217f852949ca6439821cc90d0a0ddb037801a681a7e06ba035e0367c0dca0e36038201d102b0616ad107705b98395e05d543dd257e109e0837659f48586469b040145cdab15d490c14a3118e239f91bb60dda02b8215c515ae0ad60413a15985dfc2e6d1974ace242ef02ef80c600631158809b7032d416280b1816ad16210183459b40f2707bf1fe78200a29fd1736ac940ff3a12b012b4095b079b213d814fc8cba5659239f90e808ddb0378038980e300728072b03a180e720b1703162315d0c340669464d019e43930116c428b03c9908c4079444bf829bc11dc9267533d0400465b232dd190c135e46330b278594c08ef422a822b8453e102614fc8694521021a080a7008c7035701ad1007c23ed08ca04c20477226790d28a420425801a0811fc524608028a7f45cda2ae815760fba42b7213d84bae8722463d22a38200a3ff8103e041003af03afd1d8c060d15898162858841ffd0eb10a7e42d30b1d10e948a3e11fc09d1016b42c420eb10ffe16320518858d60f1b43c103c781e34060d58890ffe11fc09ec058aa0f86479381f11627429f909f42c55162f228f847f0b16e1ffc0f1b478f2c4f85ad0b15d589eac420fd90ffe16210fd6853f23c69147c0b5a03f528f916214b0b40c1a0a7e5622228f816b423fb42c308fe058840fba49e307894bcb08cf081308fb432e23ffd2d5a1fe40fc6091593efe8694434101a600d3c0d46035701ad01b8e09ee05bf0b015172c88ce582308fb453f219711ffe8782451f02d681e6ca3e40b5687f903f1824564fbfa1a510d040698034f035180d5c06b406e3827b858140794446702df8172c8b7602dd08181090a865e449b81924fb7c1421602c29fd0ab085164a048e368200223ed1ffe8b7e05cb22dd8090aa0ac02320525c4876040944af88eb11f94100517368ffe04730a4e056482bd644ab812b012b60e9a03b403cbc1e7607a003d121e94081c0f2747a72ac8c14fc85b003068abf1146c0794453fa253c09ec2a2a15578ab31573429fd17368cba47ff0ad11578e85de0332819981d8c0efe03fe21a000b60060d53132bc552eb05b052cd0a7f43402bbc823f232e914ac0a5703aa01dc00faaa3060b142b8d0200a29f914fe8b9b48b00850857348aba055d83abc1dcc0f9f07df83df91ede860d02d80253c55f8856e451b01c850f9086f0053d01be80e382aaf022621561111e0534561b047e453f232e90c1a05b0157e228d856d02809452b0295c0ea807705181047e465d2271c57028a56052b81d500ee00f9f03ea818340b60a3024284060d56f10401423f229fd10dc086f15898253c44bc100514fe8b9b42d80adb115740abb075782078129e04f61142856e853f2abf1146c2977453fa3adc1dde07c043e4a253d5ae432e91ffe85c4057b22bdd0ce22dee08028b9b42d80ad291bb60dfe073f032d9196e8c9e031f02efd1cce8de706f3011f111f488db2e790b9b43980a044196c8cb7464f2346853f23ff81f9e07f603b201f151ff48fb707fb01e000ffc2afc451b0acd47cd42dd85cb429fd129e04f602c5053d849e610ce023f229fd49e2902f4bbf85ead0e608a7b06ed888e424744d8853fc29fd1ffc07a243400f4e846d227882c3149c838b238b91bb60dde06ed038181bfe4f9614fe8ffe027b0fef853fa3ff809ec3afe14fe8ffe027b07fc8200a11f9091c8e06438221c151bb606f006f3839f80e640746065ba762d0a000502040f2ae68200a29fd1736a97554fe2255c0958095a04ad83a680ed00f2f079d81e800f4a040e0793a3d390a4a06800306816c1554c29fd1974aad047032381d0e0a8ddb06ef0379c1bfc0e36073f01bf80e8c0558465b232dd27fa066945030326c08e423da08fc8a7f4247214d1561429fd08d82ac3438c2376c1bfc0e36073f0aaac47b411b028ac11f91974848e422e014110e2c8e2e46ed837781bf60e8606ff839fc27fa08f6465b232dd08e48c7a273d0a7f429a831e8464e53020ab08a06196f0a7f44a7813d80b142a65154d0aa6d54d2847e449f824f80898847c49b486fa954b2a97853fa11700a6889ca54f4a9a614fc8498153e01e5155188a6f07932223c0898955409d90a7e553ba14c0392e054c4e50a35d91aee868206838353c0d5c06b403688355813dca88608d8141508f90a7f4930a14d0abf423ed14fc8cba4242a1a610d040d7602a62296c260aa32710ff03398428a32de08fca23802472a8e0316423ed08fc8a7e47ffa19f0150e0a8e092d2725c27680dc7437221b950dcc8dce43410341c0d0a0d0e034401aa81af606c9036d036e81ab406b506af03698394c86a9069b827b85442079455130121509302a2a111c018b10c342a32422e012391c0c8ddb037c038fc113485790ae308fa46ff21c011bb606f0038c097882118145614fe8a9a10a9a11711394247842a60fff457382dd950ec7f9439a2167344d79fde820022e691ffeaa0d4e6881e5153400f3645a70a65d08b0040942600221c533685ee09d508fb45cd23ff81ffe89af0fef017550c2c164045bb07f9409bc8794448f8a68053248b4e1e6d047e453faa77d1d5e0ee607cf83efc1f9e8f7e4294018340b60094f027b0162844ec8e3f4390a1c891bb606f00379038180df407010226223e908f8849e209b29c703fb01d901f6e0ff603c001ff94ebc2c3cfd7429fd09ec058a1278a8608817c29f90cb8854c4dd1a14c40888134649a9865e853f22a1c151c920614fe852803400a6bd1d6e0eef07ef81fd00c1a05b004a7813d80b141d9e0efe21cc11bb606f8071f839bc1134857142bc862c8f458c57823f2a6a50918075e0763018354bbc11f91974a98f452b0295c0ee007d503ed018354614327d421c233c49d41ab80d6809ee143d06a0035207cbc2ce672be1734a9920b2022f180bc42c9e0960095f02b09fd38306816c053142977477f298982c527da8200a11f917368cba431801f1129808e7e43a12376c1bce0dda070301c0821faa4f214fea51b42ab246882c5280982c51fe7853fa3ff80ff80ebf03be01e881f5c0fc703f883fbc1f0c8ffa4293016c052b08401423f229fd155e2166474321d110e8c8ddb03780379c1bfc0ddf0382a93c94aa0a555528ea52a0b10800a14fe8a9e02a90155821fa94e0119381c15529414443b170b9b4303030585dfc100508fc873043992399d1bb606f006f3837f80e080de6023e223e908b808bb23b30a7e453fa2e6d0cb88ffe051d014b812bc28f342ff0729909a486850352a725d0dca0d07054381ac851f407fc075f81df00f440fae07e381fc41fde0ffa4294016c00c0c0c1605dfa1cc10e648e6746ed81bc01bce0dfe03820379821fa08fa53db022981f2c89fe429c818e432f41be10df48ddb0378037691dc4100508fc8a7f444f811401dfca08251f0860d1e9d060d07e781fd80ec80fb74f95047e453fa32e91ffc28d342da82dbc1d6e0eef079d83efc0fe287f64340014a0494827ee02d801628129e04f60ecf0a015196e86a44352a31980d040d071424a353c1aac8b0a08fc8a7f465d23ff851728a56052b81d500ee00f2f07cf81f541f5c87da07dba1a000a5005b002c5029fd129e04f60ecf015613bf893d31c6d0a7f47ff0a2040ff80ebf03be01e881f8e0fef07fd214a0494827ee02d80a2580b10094f0b01076783b3a0cb6465ba981c3b0e9da147cb2376c0e42939506ed038180de007ba437d013c0f96429fd1ffc0fff4557885991d0c874443a3258091bb606f006f3816181bfc0ddf038284f941fac8b4e1402a4e75228c2e6d50f28bba05dd81d781fec858a02d827da8200a29fd1736a8421410a1038176e0f4e4340014a0494827ee02d801628129e285903ca2a12518cc14c0473f21d050e848ddb03790379c1c7607220381015c108f888de15b508fb453f21971500a86a44352a725d0d040d07029c014e40d300dc7035901215415c197a458a93a903428559009a4a7fb2ce7274546150401453fa2e6d15740abb07e703f3d0d00052802c5029fd1974a4a413f7016c00adc8e3f4390a1c891bb606f0037903a180e720741065baa0881ede84f103162315d19be4f9a272aa01a0b14a0760ee8894f12b808f6853fa2e6d1974a8104318018c41d8c0efe03ff21a00409284f6408f05b03b3d0a7f5406aa0283c0429fd49e287644340029fd09ec8a2e4fb629fe4fec040044cf2559009a49673431d09fed0d0a0d660eb4a2c5853f21aa01aae06bc1293054c853f219710d489c9749d4a1a0814ec063927b50a7e454384969392e0dc74372a1b992ac804d2434101a141a1c1673435501ac41abc06a90a37a75984f7c1a01145c29fd17368cba4308818481dec0ff64340014a00c508e6f439ca376c0de00e06087e95ff82ff018344f8ca5610ffd27c452b0878093e1295847fb440bd0e6087324733a376c0de00de7037c01c101bcc0a7f427b27b1823f229fd148c544214fe84f63e59058a3e590b9a432e29e7118b60c5e062f82e7c1ffe85a90457823bd0d2a8d07035901af80d9404fe459321649096266161ffea5e402d4a795870301be814fe89e64bbf156112f689d113c842b5841c62bde15ce0fff4457823bd4860a76d45bf0100111f68a7e432e23ffd115e14b10fc6023bd172c8694434aa1a590b740b7603410341c0d0a065e434c01a780d14068e06b781af0090a8a770a4ba74a91a6a100111f68a7e47ffa22bc296208ef434a21a550d2c8682068381a140d020698034f01ab80d8c068a034701ac81ade06be036501af02518233742a00297814be04854a758525c172c8409425889379082445813a141d0465b4532065b455843a3e9a5e08fc8a7f465d29ccd14ac0a5a07dba1a001ffe860d02c5016a42d5a1d1f134ba460853fa2e6d1974a6f242ee02ee817760611030903098184e0cce03af03bd8175c0cbf07fb21a000c1a06294737a1ce10e728ddb06ef01bc01bb40e4e072f01cf00e42074002c503ffd0b5204004200a29fd2ac21d1f134b81ec94aec8550137a22d7816b4164c504d81fa9115e0abf0563891d53f1808ef4413a10e40d2a84210683810250d1498ca196e92ec0c850a7f45cda32e94daa85de05df018c00c620665076303bf80ffc86800306816284dba85a60ab08747c4d2e25530f690658473f21d011bb606f006ed038180df4910208fc8a7f465d29b190b6a0b6f03fb21a000c1a058a0ff4055843a3e2697100e07b1853fa9af90d000f4e07e781e000ec825a14bcb0400447da2e694d4685fe0ff4082202ac204d24268a12c8096205d544c3810250d028684434101a140d28069a0477a23b908a809f70242a126914ac10051736a602533a2255c12b41fe80ab08747c4d2e07924220247c853f22e690a5c095e0ab208a554d1a04d2530616738ae2062c847da29f94738a36b029c0121508a8267804cf21a910d4a86a646a721a081a0e0685068701ab80d6406bc0697148182848143009f8947a08eb0401423f23ffd4cae843802d4855844bda058a12a908d35115e14b10477a1a510d2a8682068381a600d3c06ae0359036d80dd0232d074f28b1d2b6ea0a24bfd04015312a1048102c0fff42d4855844bda0ae70587898b5115e14b10477a1a510d2a8682068381a600d3c06ae0359036d80dd0232d076b256dd1cde873846ed837781d0c0e0f0389097f84c5ca6032b1304b1106f0a7e47ffa297903f41101254429fd4756158e03ba28ac43ffa8a471232876e92f2a29f91ffe95f403d8214b812bc05a905cd282202ac21d1f0ab288a552b2a84d242f1094991a9e86a8434101a140d2806840e9fa2c582f108b154a4c86850d510a5f42710a7f4523832d93af832de158c25ee1e9c0fcf03c001d912f2c23ed14fe865c465d23ff814b60536114aa19a541581473067301215185c1298032f218e5028c371d0dca8dce434101a140d100694034222a582c524f187ffa16a92d3432e91c4c0e8646011583044d211310802847e443d821f820c6209e08028b9b455d02aec157c058a02b7238fd0e428ddb037808fdc0e72315e1ffc971e0cac85e2195d062002b50b0685f3856a847da19711ffe85c224ff1cca195f084610bf0b9a432e219100c8c065e463385d5929ca1b451b4c86d4434101a140d1006944b5525684ff3236990da88685034401a681a1e957e1734a1dc0cb920884abb06964abf0b9b4607818305dfc1824189e0626062701810b2dc1a511a5c8d2f4b04a1a081a1c06880368835381b8c1fe64a751fe6133f040145cda4a1d15bc856402b282efd104e85f805f7811b82ea805a4427c8165028345098243008fa4d578100517368ad6056b82efd104e8c7f26710401470781c4809c484e0441d097b86ff28c611bb6073046110cba474304f51050c87ac703494e5439a254a0368a32bd0d0406a44a9f0fff42d41c9487ffa2d3d1ebc7f992a5423ed1b7e8dc6434101a200d020698069789544477430dd1f9c5325159c231c451c1216173484d24268a1798447e94621734865c4aa588220195c8caf4637018d40baa85f40643854d832f41a080d5c27be18fe097617b5251809a30b9a432e28734195e8cae4323019100baa8c67032f2371d0dca8dce434101a140d100694034223d8861b95e485cd22f1c3fbca3b9133d0e164386a376c0de40e060380843f447d48f1c53fc1b454798369a17348caf51d88cae8a8f17e88200223ed14fc8b9a432e23ff80cbc8644032b218d80c02856802f702cf90b08965042128126414ec11160994473a1a0e366a0cb88fff522b21b390d0424ef465d8931d0b8048aa0b228590463788b6853fa1554867c29fd09ec93ae0cb88dc70b212191032f4936853fc1971195e8cae431a140e87ffa119039c685c0034a247a459d43b3c44fa1e020ac05996153e0aa602aaa4d6926687cf5153e0aa605578403d2afc074443a321bc01bce0ddf0382a440853fa1554f9ec19710d880dc71261865e87ffa16e80c681221172d0c3f0b0b0b9a432e21a050d088d0f434101a140d100dbf037281b503fcc0caf4657218d80c6887020c6c175614fc8fff422aa07f8200a2e6d104e93ab4345248e124da484853fa279c186e16392c1f0681434324ed10d040d0e035201ac42c808d5f28e711600ff887eb8492024930803174a462ba311921c415c10ae28ad724f50fff42d4876687ffa16a43a541c811bbc0e4e039501cf028b015ea1c7e93d325e90fff42d482d383c5416303fa47c0616be4bb214fc8a3f476f0c370270a56b8adbc31bc32b4326c517485cd1a947f990f4c18b127a015f227a639be2b6e8e6f439ca376c0de0073003861293832b21ac91a0e1b820b5c8f0a09ac9cda09ab1d3f434a21a080d300dc7402322c71ebf15ba0a090718438ca376c1bbc0e1603771245865d22d5c87b43ffd0b988b9742dd02dd909341a681b3e06e547cb0a7e42a4a3f88368a36990d040685036701b95179c1a11202080c2115c563e09ac8420500c8e1782c49f2c86378caf82c4886090d0413245dfc23ed0d3010ae27710cba439821cc91bb606f0073781d10209818b21ffe8694434b21a080d0a0dc706cf84968ad6c3ffd0d308d37434101a200d9c0dce092d0b97847da1a510d2a8682068381a600d8c06ca0242a2c5901ac11f90940049e0b4b08fb47ffa22bc11de8694434aa1a081a0e0698036301b28090a8b1621a90a7e451d828dc3de4475d1bb60dda044d27c4544f21c321c2c926e0e190fff4a5888d29297829fa19748e56074304f9c334c85e8316429f913be267a0cb88fff432f21704b28431b80c6a89422816559e28f811da108c11da278c26fa14f4559e40463ffe14fc8a87054701524152c125a49da0371d1b9c8682034401a501a6e08ee51d808ef823204d1908ec8886020b040982972200853793b48340a1a110d040685036701a680dca80464630231142a92320821921008218c8c61188c126847742e691ffc060242e70c06830aa05182610130029e413904d7c1c009f2c2e693fcc14655140232b909a285e642ab0400447da738c3960121627b613160800a2af0ac708e890d0406940477223bd08cc8a921ffe869806e3855110d2c868540490400453f28c31392e13b411c321a080d2806b106bb08dc90a988456092d210250dc884c2068382679298c86b504fb1fe58200229f90d680dc7092d08a550a988d77435e2341c0d0a06b2034b08dc908ac04740204a1308133c89f6143d0400423aa1194081284b104cf2285827e4100117348698434ca1a690d040d07034281a500d4806b1035a81a101abc23524a39859cd2c8085f005ef012c408128465023aa27d8288c2e6909a484d14e92212c9183c3ffd0b5214b102e622e5d0b7412c42511063e177f0a7e432e23ffd467205cc45cba16e82b4e92c4034104a611aec487e14fc8a87297308fb453f23ffd0a989473105605995090a84b105bb12b8853f225780a5c1665431d09fe864d8516853fa39f90e808ddb0378038180e38536614fe8a9e087ea538098e42e6d196e8cb6431f10f286ff21c091bb60de7039803a180e84454225fe047c4237044e8229c4542392e13b43a490c9f046f0a2e89168b9b8687a26180d1006d40bab0a7e451b028e83de47260334c1120224c1005173684d5426b2263c131c4972196e8cb642fe12b682c48860910b419711ffe85cc45cba16e88bb4151066f4100514fe8b9b4e7c0315d3a228ddb071f839f83b0e857142b8232dd196c87314733215940bf40c7e06ef01bc8104e8719073701cf80e2a085a021602b5c0c488ca6427c029e828ac2efd0e828bf6037901c3426ac30dc088057ea1abc0d6627470d070da5139504d78137140308439030a086ac44d440fc200c100508fc886e0437889685cda135923f24eae2682a00e0367288106cfc29f9150e0a8e092d24ed01b8e8dce434101a200d280d372a89045608131307196f069648af8b9686ef0e0f847da1a050d088682034281a500d3408ee4242a118914a4882053f4231c39c6079449af032d9299028be080088ef4ab588ee853fa14a0fff423ed11de88ee422a92358390a1c890de006f20846140c86d301b843fcc32be39288bfe05ff967e8390a1bc037d41005221211fa08028b9b455d02aec56fc23e9355e141244cc8dbf4371237190d040d0e034401a041a9c0d2f41cf0a7f45cd232bd195c8c6602f3031b8190c04d24b0483c9d42e608ef447721e51114c046202908582c5074502438b430dd125c560c44d42e690cb886d106e3a1c0831b0caf8220057f0270c29fd154c100f4af084e086d307f98e53429fd153e100f4a2589da8368a1a08b644599c697c11e5144c141a1c9c15ea0df0498608fc8e6f473b2376c1bce0e0606fb84984247422692aa4393a08008b9a434203698081284b50bab065c47ffa36fd0dc2a1b4434101a141b8e0d9f10ea865e837c237dd1bb60de7039803a181cec21a0216f1ce11107a376c0df00e6f0f96250d085bc38181d0c1f2c4af710b7827721ea847da86f853f4153127680d76435e21a080d0a0698034b1544853f213b90ea429fd1d0c874646ed8379c1c6c07050ac18558832e2321c0cbc8dc74372a37390d040685034401a500d0852ca2336315a14de86ea1734865c434c21a691a6e8682034281a201b7e0da606e7032b9195e863543830a7e432e236fd43688682029893da85bd0b96853f229bd0d3429fd0a6a0c7a0a0d0a7f44a7847986e3287290d1034be39c672f208fc8a7f42ac228b90a68416e14fe868003070659863701979190e17561b7ea1ba4341014c09dd429f91ffe86e150da21a14128c4b5211f68a7e46dfa1b850d040685034c01af02300444a402e1be6107e12fa0e4ca19e1c9d0646195d054c49da01af125da74fe0802885609a90b9b4302a18386ed837780e70865a0df08df746ed8379c1cec073007430403d0c3c862d1bb48ddf46ed81bc00df00711038815eb8200a209d097015c109ad0b9b462b218b117dc060a177f073043992399d1bb606f006f381be00e087cda1cde8e7646ed8379c1bb40e063e61215c14ff065c4352235390d040d0e06e381b88195e8cae4322832380cbc8c672de50a7f50728cba85cd21971195e8cae4637018d40c8a0c8e38170a9f055301554155e157e112f0f9b07dd918082fa05d5863d0505823f229fd19748a9a053d814f8091c8e064382a376c1bce071603a30141518f419a61c1ca0561c1f0a7f45cda3ff81774075e077b03fbd1fec8680027b207c87ffa16e827382e5a0800865c5093284bd0cbc84582c8d0400432e23ffd42428b7f021d0591832f412b80c2826fa11f6865c50890fff908a88fb821f089a847da19711ffe8b7f02e0019791b8e8dce434101a200d380d3740070698034f024e8242c2dfc0b80482e14fe8b9b505322efd0a7c0c9b0398a503451743198657c26bd00c41c24132e5d6211f68a7e47ffa2dd80b740485421e082b00a988a6642588116841bc14b82a6423ed1ffe8b9642e002dfc090a9305022c010e84934729909600685026921a69059c1a500d4804d1502804d2867f033ec334c18705dfc66712dd420cd0ce8a5ae4becc29f914fe8cba47ff072bc394207ba47cb229e80ab08a5b029a815310cd2a0ac0673053c847da29f917348fff42970729912bc0685026921a681a7e06bc06cf81b940d4886a54e4ba82b00d040d070242a1b440d640b7602eaa81b05cb41a911a9c8682068701a04ab6411640c7227fa11f68fff424d024dc09382060172d0b9b465d218600c345126225639be08fc8e06038a01c60091c84f82bbf047e465d23ffd0b88092e03390b7b85cda39bd0e708ddb06ef01cc01c5c163a177f0b9b465d22efd2cb694450e6506d146d321b510d040685034401a500d340d0f2a89053005bb0926837c089a853fa2e6d19748611030903338199e0f1a462b2253c0a5053da0c70164211f68fff434a01b39032429f90cb88a5e022c8153113fc8676031c924085cb223bd11dc88a7246b08fb453f219711ffe85c505bb016e8279812160e22871246ed837781bb40e06037c9f2c89468a7e8ff6040082fa04d1834101a140d300dc706cfa011853fa14a032cc39f90e808ddb0378037681c0c06fa3e5908fb434c01b30407612163c6623be1ffe846439b708ae0477a2c9922c21a561ffe8b76022a8592865ba78b065b43ffd0d028684434101a140d9c06e502e6280505cbc1d781dec14f629f50d9f02e622e5d11f6865c47ffa2dfc0b8048be186e062c49e815e486ef06f484af14c786ef039382be41a149eac23ed0cb891841fff0fff492d123b84f70510847da3ffd0d028684434101a140d9c069a02e622e5d0b784bba124c12160b601d9d3b33095f13750b0f3e7b05b03b7f0b5a0ff823a1939928ddb03271214853f23ffd19f41fe642a624e84368c510871fc2d683c70115049ae174a8477223bd109c0419081305a91fff11603b7f133e17351d41173506ce46cfa1a080d0a0681034b1f7f85cd212c009a485e1137506f846fba376c1bce07300743039d885bc31d8593c7e940ec80fb703c001e981ff61c9709da049691b8e86e446e721a081a0e0688034a01ac40d6a0d370a5503c7d16b60fda4fd587eb83f641781087e87cb1219c06f849e990b78737a376c1c0c10fd29ed0de646f38399ce70c29fd26b68525052301f153e123e6a14fe8b9a432e23ff816b405b00fa8a175018b6062e062f0317c0ec4077e03ec82e7c0ba4078e47eba7e303eaa1f8543000293c3ed23d6e11f68681434221a080d0a0694034d1f4587ff07d540c001f6907ada7dec080088ef4477222b893341a510d2a8682068381ad00d641f6f07cba7dc01f0e88af13f714fe3e3308ce0a210e6f439ca376c0de007303e2504004fac21a510d2a8d2e43410341c1a1c06cc03650353809a284d24c258102508cc04280b3d14aa4477a7428477436bd0db28682068716a8847da4ed024b48dc746e721a080d100694069b87d050f02879a4477a23b908c80455090b14aa078781d980e9417810f9aa1cc11cce8ddb06f381be01bcc7cb224e01ce10f92a39d91bce0df73e59145c4258099e849384608200a11f92b061261044d211312f36123a17368c574316242dd1d0c9cc94ac18376c0bf406f8056fa15e444d4745823ae8ddb0743042dd0e7286f003860473939b4135a08028ac604bb8770056fc100526c82e6e08009d244f81859cd2c80864a3ae50b9a42f11d6e8200223ed14fe9e5142aa07bc43dc6844e048381de01df40eff492d214a01b8e95690ecb08fb453fa12100eb807600763a49690a50052606e3a1d250ea0868204579568847da29fd0cb89eda429501e541f4c0faf0ead0fb6853fa7b590f4c8a4f3c6d0a7f4f6321f500fb20fb749da049690a500a4702930371d1e1e8f8e47bda1a080d2874fe14fe8b9a4f3d07ae1173c05d103fd21e31148e0a4f029301f291eae9eab0f830a7f45cd27a11148e0a4f0293078c93d4c8b9f02e901e391eb68f8744578558411de9d2b49d006948e4b84ed024b48dc7437221b991b9c86820683834380d1006940355035680d520d370e7e852a80ecc0f0643c2a74913acc09ae0783a795420901e1208028b9b4737a1ce51bb606f006ed1e5d87fd83c7d2768125a46e3a37390d040688034a034dce77c29fd0a50135b4292829180ec8078007fd81fe80f8a8f9a4e4b84ed024b49d2446e3a1b910dcc86820683834380d540d5a035487598135c07b54f2a841207bbc1cc00e42057142b822b18158e0bbf42b6082785cd225fc39a485ee298d0a7f4f0f81d901f6c0ec707db81e001dfe07a607fd81fe82768125a46e3a37390d040688034a034dc29540f1f44a7853d83b3a1602216f1dbd1975061a21cd079e07a30725ca2fc51e84fdc1ef11f2e0786445784969257a23be3bea2e6e17368dda46f325ce51bb60de70737839f81cce0c57465ba77cc65b411f917368cba4edfa14a414ac0a57029603a980ea80ede03b801e580fa807d903308331c24b493b406e3a1b910dca8dce43410341c0d0a0688034a01ad41abc0d370a5503c3d3be41dac05cda32dd196c9da14390a1bc00e720c574316217e4a4ec1005173687304398a399d1bb60dde06f3838580e2c0e3f073b839f80e32073e06f3015c50ae08cb7465b22f5817ee0c860321213e813dc1dc403d4277341f1c9dd00413a2168085814560802883f045d85048200210050a100a1f46532130815ae0409420a08278200a473909ac84ba042d0827865d276c50e60873246ed81bc01cde0e7e03a20315d0c588cb7465b2337c87342e6d3b0e8ddb0743076990e808741437801bc80e72072223870cb7465b243dc3b4293aa18af0b9b42b8a76002b847648200c10050e60873248e591b48200a761d1bb60e060743043f43b16874143a1246590de40de7039101c088c442e6d19748cb74ebf0cb685cda38fc1cfc057142b8232dd196c8bd605fb8bbf831f031e888bc2e6d19748c9b064f1120820022e693a489d6e02eaa5901130c04b10289211a4204c1001173485ce05e38531913fc84c2022d040985cd22578272a164044d781784a63c29fd1ffc0528052783c6d26883d6a149e0f4f453fa2e690a500a47029303c390f8c8f7a4e9d874fd0d288695469721a081a0e0d0e035a01b440d640d4e0a37874910baa8bde02f80a1f8200223bd11dc84562ad50b9a4340a34191a1e8682068381a200d4806b1035a81b5028de05d544c30134517bc287e1ffc1d244300236bd0db286820687155c82002134509a484c2025884098355235590d040d07034081a600d2a55120e649cd62a1d0dda46f32376c1bce0e6723af0dda03980445925ac738a1d9e076649a2076a820023ff80d30869a434101a140d480daf0b2021a100c0004190a430409853fa14a00a4c074a4aa207518737a376c1bb40e6f439ca376c0de0073003909ce28200223ed14fe95440477223bd0f8a852107cd21194118e157f0813046411dd126a08030dda46efa376c0de00e6f03a210b782e00b3b8200a2e6d09740976248f06f00382158386ed83818ac1c25fc27442e6912fe139504cf227b8178e0a1f45ef05d585cda3a190e888ddb0378039bc0e6410f10c590b9a432e23ffd19ae0c672d030400447da36fd1b8c8682034401a040d300d2f0242a23bd11dc88a724cd04d2425801001173484d24268a257c098204c03933068403530369809a484b0392d040045cd2134909a2895f025802618098416bc0bab0c4613b5138e14fd0b9a4b6485d58200229f91734865c47ff03ffd334896ea0cd7071a909520956074b0101028be86a44352a1a991a9c8682068381a141a1c0dc70347035581b6c06bc06cf81b88195c8caf431a019790cea067402a622e590a6005b9030b021d84ddc100111f68b9a47ffa6fa50810089b0227024180e900ece076f01dc40eec0779077d8201c11fe04810df60706438848682035c81b441b8e06ea02eaa5f5009a285f404c302f9809820cae4370a1a140d7819ec42e08cee853f229fd1734865c47ffa1a500d480d7606df823bc09a484d142a6232b9195e876542570257812fc0a5b0298832180be80c6603b6217550a4a0da6434281b940cbc86440322819d01dce8edb45cba23780b0c047e4d810a7f853f22e690cb885400e03a1a080d480dbf0268a32b9195e85f4033a818d00baa865e46d321a14372c2e690cb88ffe07ffa353c0d7206d102eaa5f5009a285f404c301304195c89af029e21b8119760676068382e590d1c0d5606db016e40c2c087609bd0b9a436725a706cfc10011734865c47ffa68e90ab2055a02ae01d541d5c077203cc83e780fbc07e003f281014101c0ba60d31a31980c680c6f03df26d9837341bb54de202e590d9c8d9f434101a141b8e06e1032f219d4657419711ffe8676032f2371d0dc88682068381a901b7e06de0268a32b90a1a0b7e192f0a7e432e23ffd37460b964dd5032b90ce8065e498284e886e3c29f91b7e86e1434101a1429d686bc260108fb453f21b390da08682034401a601af41300090b08fb453f219711ffe88fe0db686dd10d040d4603560371c29d6065e45cb236791b3e86d0468381a140d100692036501a580d4c06e106bd0164509a484d1465721531116c8ce703228136811dc84c5424c84e987ffa1a440d9206ce02c8a2e59258822da11f68a7e432e23ffd09380a7709cb8b96853f229fd0cb88fff42dc02dd8163e1b26032f24a611b8e86e4424c01a081a0e06940352035d81b7e0d3e06a38356811de04d24268a32b90f1084ae029282c3c368a850d029d04c5853f23ffd0a988a5b026d0170814fe9b3544bf814381edc893a42788110814fe894f2ecb0a7f465d23e3d098a84440274a30e809ec094f086705d6c29ec1790462b214f8826423ed08fc8a7e453fa19711ffe9a9d0657232180ce8067503220339c0c8a07dc47c7a148435f80485434c21a080d2806a406bb01b3811de04d24268a1531172e87884257025f814b60586046f05d5116b6054e054f02a7c14f66ad214fc8a7f47ffa126035b004d1435221a991a9c86820342834381a4c069e035e0367c1a5c054c45cba23bc14b6058603c4211a811bc093a45ad811101edc84f1053d05d512ef289960807a4578a6a425f8359404d24352235390d040d0e069301a781a8c06ac0375034b83544131608fc8a7e453fa3ffd095c1aae434101a501aec06ce047781531172e8788452d8161811bc0b5b0baa21538153c0a9f0bc08123908b80a0f447b24cf4717429f91a4c069e06a301ab00dd404c54d4f015310d788685034b023bc08d41a6c4272893a826d1a68847da29f914fe8fff46dfa1b850dc48dc6434101a141a1c0688069301a600d3c0d46035601ba82b4e06bc06cf835381a5e048545cba134909a288ef024c029dc0b0c078842a62149414b604da0d36225fc0c8a0f6e4b21013c40fb88b5b04a785d9521a0888e089d102f832e2131534ce8ce7022204e98b21033b908d409ce127508fb453f219711ffe8caf46dfa1b810dc286e246e321a081a0e0685068701a200d300d4603560371c0d2406ca035e035381a5e059042692134516ec05ba04af012150cbc96f6453b823b90a9888c7024c81368098a8c3f09d30400447da29f914fe8b9a432e23ff81ffe99d14bea0559009a484d14be7a12b812be05f404c302f980982098704330219c086a0e8f074b83a980eac075a075d01d840900048203a921d41195c8e9f4290836fd0dc086e146e3213c414f40682068381a140d100d26035c81b181b8e06ea0349035580d7c06ca06db01af01b3e0d2f0cf2867b1197619ef42dc8185809bc8540067722dfc251808d6047701584b7b43ffd172c8b7f33cf0a7e432e219790a7805310a9908d604771633832e23ffd18cc0634032f267780b822e5a14fe8ffe07ffa16e4163e06160477813790b120749452d8253c2eb65dbe080088fb45cd219712de405d54269213450da286d246d3225780d040d07034281a501b7e0d4706ad01b94195c8caf4bf4218d0163e065e4477819d419ce06450b99210d0086a0406027484c585cd22e9c0ba80760077d017482de4167e026922578b99429fd31aa199c43b003be81ece89e7058798bf8200223ed17348fff4cc221020089c089e0403864890dc086e24683834380d4206be03650353809a49923059321649179c05b90ac30400447da29f91734865c47ffa6481101e0434021b02018080c04800241064891b7e86e04370a1b891b8c8682068381a141a1c068806a301ae40d8806c603688371c0d2406a106b781af80d9406bc06cf835381a5e04d24268a648c328285ba02dc81979329285ce02fa82f9812dc8585433b02dfc0a98928c02b0827dc593429f9173485d54259029980a988a76029c84c585cd23ffd172c993502eaa12c8179c0b2742c8222d9162c859a11dd0a7e45cd219711ffe85ce04c30130412dc9927433b02dfc0a98928c04fb8592853f219710cbc853c273f063629490caf431b187285cd26250322e86820352036fc09a28cae42fa1829832e21a040d3006c603688371c31e6190d0657a635ca88c10011ffe86e04370a1b891a0e0685068701b281b3e0d4e05cb2134909a298fc0204a261cc18410010cb88fff420c820d80b228b27458b218d086c4100111f68a7e45cd219711ffe8b7602dd012150cbc8a770c6ba1b810dc286e2468381a141a1c0d6f035e035380a9884d24268a2999096404b10b4e85d586572321cc14c29f90cb88fff47a30517d0d4886a54353235390d040d070342834381b8e0d6f035e0367c0dc40cae4657a18d018de614608008b9a47ffa6250309085d20bea0134909a285f404c382f98195c8dbf437021b850d040d07034281a040d3006c606e381b281b3e0409420c820d8313a0b9642c8a2c9d162c86342c7708fb453f23ffd16ec05ba0ad38121524808a772ca10400447da29f91734865c47ffa15680ab807e402028174030e48dbf437021b850dc48682068381a141a1c069806e381a840d9406bc06a70134912dc8c6f059321641092209f702dd1815853f219711ffe8cae4657a18d018de185e04b7013490d4886a5435321a081a0e068506e3835bc0d780d9f30a30a7e432e23ffd0d4086a1435121a081a0e068506e3835dc1b3c06b8032f219d40ce8054c45cb22dd85334100108320836164d0a7f45cd260c118b407a403ec81f981fce07f905cf83d9d2cfc078e44a781100113486f846fba376c1bce07300743039d8201e5d2a2fd818294371234381a9c04d24c0984d1847da29f91734865c47ffa32bd2fd08636031a031bc16ec05d54368a36990d04068506b7035d80d3406e528ef04854a3a065e820022e690cb88ffe07ffa36fd0dc08dc643410341c0d100681034c01b040d8806c6036601b440db806920365034bc2954057202eaa12c80c6c0bce04b305bd908128b164213013000850084e05bf0161529d82cfa1ffe85b90bf422c38a90c2e690cb88fff4657232bd0c6c063402eaa1b451b4c8682034281b380dca11f2172d0b9a4be1217440ba417cf46a725f2d1a1c063403710caf85cd213452d9285f429c7065c4352235390d040d0e06e381b880cbc8c87195d0a7f47ff05cc90c200ebb03bd03cfc0fa807e107ef03fb90ff0078c43e0a149422c0058a053fa253c219c100f0a7b05e640802847e453fa5e042ef2974a429a01cc11cce848e46ed8379c0df00de6044d21131087c0446104f047e4bc085d290e608ddb037c0113124c2093f091d0401423f229fd2eaa957e02ac221fc087c0e3646ed837681c0c082742472111822643819233607044382a1bc01bce073203a3174a8a70040bc2ede90fd470321c151bb60de7073781d1885bc29fd29c005584817838d91c748ddb037903a180e7442de2ec695530899047e4703012390898845c043f824bd265c1be6201e974748660e86823f2381820b656722afc226a11bc0b5b0ace214611bb6071946ff037780ddc0e0727f3102f216f0e1e0713143d8200a29fd154c100f474321d111bb606f0038b0377c141e88bb104f0fff45bf0b9686ed237991bb60de707378399c205e18b2080088fb453f22e690cb88fff4b790134909a2895f0b8521a081aec06ce06df856ac195c8caf42eaa18d00da48da6436a2341c0d0a0688069f01a680dca0d0f032f210250cea06740427010980a988b96449d01248242c2e690cb886d102eaa316c18bc15ab437021b851a0e0685034901af80d940d9f0b7b215851ffe85b9058705cc87ffa1641164c8b76116d0b9a4352235390d040d0e036881b882b5617560c6c04b00657a57bc269423ed14fc8b9a432e25a9d0d0406940352035d82a7e88ee4477a5b250be80be6022a834190d088d070342837580d3406e50242a1268126c054c4677014c432f45a8020041001173486940352054fd2d0a08ee4477a13490baa884e020c81b51081286881a1f0b9a4b42a1a080d0206980a55234b91a5e8d0e0344035381b8c5a5a0d488d4e4341034380d0206982ad90400434081a6029548d2e46870353809a484d144af8261c204c1a080d0a06d1035301b840baa968209a308fb432e23ffd16cc0b6705cb218d82bec367e0c6c0caf46dfa37190d040688034081a60b29c2e691b7e153f42fa0cae85cb217552aa21b3a1734966f434101a501b7e15ab02eaa36990da886850344167185cd23ff8a42c1a681a1e52aa17348681034c01b44295485d54697a56ad0d10371a115c4f0e17349640434101a040d3006d10a55217551a5c95e527b715a417371658032905a2846f8b46847da594853f41a081b7e195a1a5e52aa0d301111032e2371c0dd40cee0cbd047e47ffa17100af48af7424b0b7b8372a10250d0a1a121a0e34ea0800963f17350ffe292b0ab602ae03e6c1f76437616fe49020c7c141a1c8e872546ed81bc81cde074526c10dbf437021a081a0e06c6034901b282b6208b60b25047e42bd22bdd092c58721ffe85c4056b816c42b8c1c592c2e38ba17368cba4318018c8283432e91ffe85c403380b7b84b78a0f86ed837781d0c07382c07100f43a2a2b990de41c9615cc511a1bb60e4715cd13cd1c0d07164a048a2f834a234b90d040d0e036883538a32c403cadbc1d110de0118b2353118b237b0440027121c491bbc57b209c495ae0c5906d14ac60da6834281b84657c100517368aba02af030dcae3445a46a7439d91bce37de0df2226a0b120440044ba18a909c489d609b30d0e1a9d05890220057c822004e2889587118add050582360a2e8200a11f914fe8cba4533825bc2b968dde070f81c48138c84e044370296809b2862204c7818a52520269e17368e17039c0269d17ec18a60b120440288d0738494a04e08a0f84d6870b2385d1bb60dde070f01c4809b213821c5c8dde070b84d6861b82c3c31642e691ffc060205e785d585cd2197118bc2c5a25281ce20b9895a7172f0b9a432e2316c0c5c195a1ffe8b7602dd14eb85dfa1cc10e648ddb0378039bc0e88100f18ad0a7f438a01c600a308519429084f88232048585cd21f840fcc175617348c5a03fc05d5842784098340a1a110d040685034d15878220030dc4e343ffd0d2806ce0a9105cc823f229fd094a094e091d08a7090b0a7f437c237d91bb606f20743038e8aac423ed14fc84d14353235390d0a0d0e035e034b80a98849011df0d2e295508a702328409834101a50477c38781c4c4f762ac20a7e44ef825789edc1a911a9c8682068701a040d300d2e2a8904004a9c8a7e88078558838481c60132e14621c4c8ddb0df10dde0df306820da309ef09f90400447da23bd089c0dbf46e321a080d100681034c034bc11de946b11dd0a7e4290028fc7834100114fc8694035001a9011de84d1426821064a91c100114fc8dc74372a37390d040685034401a500d4006a40342034dc11de88ee4268a13410832146b04ef896e891c8b9787ffa36fd29ea1b860cb88fff42dc817310d9c8d9f434101a141b8e06e10657232bd190e06340cbd047c499a105b8200a1cc11cce8ddb06f381be01c2c0de6044d2113109aa926209ad064607ffa2df80ad016720e608e6746ed8379c9a442e6d197486110309062a884f1098834101a141b3e05cc45cba16f016ee53ae0cb88ffe06738620847da19711ffe869806e391828a058dda86ef06ee866f065e865721a050d0436fe14fe873043992376c0de00e360382043f42ac42e6d197485e8066f8640874321d191bb60de706ff01c1421fa23da173684be05dfa263c4d3c2c387ffc526038c451e053f43ff80d480daf04cf213450964180214fe8528196f0ddf49e2100f854382a38152c125a49da0371d1b9c8682034401a501a6e52aa0d9c8d9f434101a140d020698034b0100111f688ef447721154115c519e18de25ba0e60873246ed81bc01cfc074427fb05e8177f0fff42e622e5d0b844a261bb639fa110c08c6277106a406d784f6c0c00134a11f68b9a468b01a600da2048542eaa2218118c056904c38429842704d182eaa18010da286821b5f0a7e452f011500a988475427e214284f7c1a551a0e1aca0a5c26ea090a865e4533029dc2a6412c828de899e428489ef85cd212c813f485e209a50400447da115808a804094463048585cd24ffc26941b8432b429f914740a3e0f0b040045cd212a8a2842e6909a2899e45e3896e85cda1659165c85e8045f0641853f218d414be337a08008b9a4254826783c84403c85bc389d1bbc3a1e0cd28bbf49af874489e88af7830d13c586f38746829c048586ed81cc0938429fd11ee855408f504d813b50a7f452713f6871fa376c0e600e860807927082370b4683a32379c382c3ff80fe28c1e1ead0c360cd3141f201708fa423e222e88bac2e6d239c84d644c792b786ed2377d1bb606f006ff01c1095e4263c5dfc29fd1c2c870d492aa376c0de404a606ed038180e024f960a2a94091bfd0a7e432e2150014be05124322865e86ef07198380847c86ed8e16870b2376c38c41001105c041609fd04004204a10c10d0286821a2f06820d3113db05ff85d5865d232dd196c8c7a21e70a7f429284c909f7c38fd0e448ddb0379037681c0c0701087e93e586ed2377d1bb606f006ff01c1021fa11f227ae32ea188c19a60802847e423e223e911b4046e0247222dc413c136027641b442eac4f645cd4371c32f413490be0267a19de06780b4506e524b506500cd30ddb0e61112b201f062c47272377839c44bb46cfc376c71fc24e914ee197a08fc8a7f449d824f82ac41a08355419a50de01d12106e88ef49a5868a873f21d051bb606f206ed01cc09dcc1a60242c1c34949c23ed0d30069e09a30485853f21a050d0886820342835d80dca4e2209920c9e0a2d05ea097d12650e7306a44352a1a081a0e06ae0359027bc4fd415310d0435da0d041a0614be1532193619a60d0a1a9a19bc8d9e468386e88623018844cd4197922da1b3a14fc897f0537829f90a5c095e04cf21a910d4c868203428371c0d78125a0a990ffe03fe03afc1f5c0fef099684df826d0936e21fb0401453fa32e9155e0cfb067f019a51d0c874443a32376c0de00de706ff0377c0e0a4bae0e08870543780379c0e644c3a0de01c0223d04b8a1ffc0c1f03068f5a82640132492e414a00a4a1f16201e18b20de01cca0f288c9f1e6d133c0e810a7f4294029387af4432c3984135912ec2efe0de4070d248b0b9a461f833b90b0884ea459b934a851b029bc2a64341c34ac14380bea325a1c2c0de6248b0fff42e1093a8200210b810bc10261ffe8b9742e1133b85ff930686ef0dff8378073987ffa173124402e5e0978283e24b48d3e468386e48200a23e908f888b7046d882782c5089686ef07068200a39f90e848ddb06f3837681c0c0702087e92eb8200a11f9113e045011ef046812750fff43ba22d3c3b3438190e0a8ddb06f3839f80e8c45421736857142b822b5c15ac11bd05dfa17a431641d1888ec376c08dc440608fc848c048d02c3c85bc1bc83a0c2ff82eac23ed14fc865c4298014c4905c14c02a641d09224c450e161e4be21ffe85a907ffa16a078fc2e6d0ae2857045631291871fa1c891bb606f2074301d048a841708242c1a1434b42c3c92f447b4909c19710d8206c406e3815c80cbc8c3f160f05f4192d121e08ff84b54200c197119748fff42df017040cbc866a0334a326833d4413c3a0c481c909c1af02a6423ed0cb88fff42dd02dd825880485494c21a610ce80682034a036fc11de8b1f0cad08fb432e23ffd126c0b8604772197922da1a5221fa11ed22210e86039c902c82b08591825c8bbf85eb8bbf847da29f90cb88fff42e202b980b8405c1094c017310d9c8d9e43410341c0d3006c606e381ba0090a928c032f214c82454866a031a02afc16f60cde430a057a847da197124e63ffe1c2e8dde0e2511ce492584d6856b0bbf89320739832f218d00a64337a08008b9a42ae0b1687ffa16e8941c2d580ae2840145ab1269847da19711ffe8b760242a34dd0b82068806e7065e856388278200a2e6d0af8857a441d817b0923c16e816ec482e241212161c7e872146ed81bc01d0c0739216f057148f881594413c1a0834a41198204c1bc0390c1bc0386418d066f420e892ec29fd129c087f113505620ae30856104f0bbf44bb8827853f219711ffe8cf7033e065e823f238590e1a8ddb0379038180e0210fd02472236823e41005173684b9025c02efd0994209e080291ce426b213200974209e1734865c42e88174832f42138204c173124682e5e11f688ef447721244126c121611f6865c47ffa17080b82048545bd065e83040301c5dfc4000413c23ed0cb88fff434c0371c090a865e45bb018d08b4445982c841704908419d82a6437691bbe8ddb0378039f80e8844760e6491e8437801c1087ec39f865b423e908bc209e1bb6381a11f6865c47ffa16f016ee0485432f234dd0d10373a23fe047c48f6a235c1c0c90f006ed839f888ec37f90e048ddb06f383a180e84447614fe8b9b427a8473909ac8c5744bb91cf833a065e85cda15c10ae2856c223d047e423e223e911ae43a60d041b320802847e439821cc91cce8ddb03780379c1bfc070406f3011f111f488ba022f0123911ae209e17368e160737818b118ae91ce426b217a817ec2efe14fe84f509ab094f14ff0ddb0378037f81c7e070402b8243f4085811f20ae08571462ba18b10bf405e9177f04014737a1ce51bb606f006ed038180e000721233d0401439821cc91cce8ddb03780379c1bfc0e3f0382037988cf410051d0c874443a32376c0de00de706ff038fc1bbe070502b8a209d21fa46321bb639be1ffe8b7e08c3241685cbc10051cfc874143a12376c0de40de706ed01c880e044162107c23ea080287000390811f1085815c21ffe8b7e0b030b7602dd01215170c197a11f68a7e47ffa1288128c12160cb88fff43620371c0b0285c10cbd08da091d0a7f427b110087ffa16e40b98857648688d9e83410dc7865d233bc0cf02d1e1a1c1b8a0b2085cc43652341c6cf41b290a988d071aef0d070d9504f614ff06851b3f0401423f222ec08b844260cb88b264364a1b290d040d0706e381b800cbc86450cad0b9b48920cba8200a11f91d0c874443a32376c0de00de706ff0377c0e0a44be0802847e473f21d091bb60de706ed038180e0444be0802847e439821cc91cce8ddb03780379c1bfc070406f3011f111f48827446d10f986ed8e86823702b5c08f890500ae10de70237104e865ba32d91934064e0334a31dc5dfc15905dfc2e6d19748cb7465b218f018f610e00cd30b9b465ba32d918f643860a98853a090b0401423f211f111f488da045d01178091c8827438221bc06efc3a1921e08ddb046d037f823e429fd129e058a2195047e453fa1290094c123a116e123a0b503ffe21d032ea196e8cb6431e03268334c19385dfc18605dfc11f91d0c874646ed8379c1bfc070521bf08ba091d0cb64872833bc334c2e6d196e8cb6463b817e45dfc19305dfc1239117423ea0cb88fff43660371c0b388b7f0cbd0bbf45630adf88698b9685bb059182dd065e83428d9686838d8788652403d1d0c90874854a376c6ff4100508fc90ba439821cc91cce8ddb03780379c0df00dfe0382037980898889a48311079885a8421c2130062c48568c57884f018b118ae9062437801c00215242b60888121617368cba430c018688134100508fc8e8643a32376c1bce06f80382811311134842a20e90401473b241c51bce042a06fb844c8200a11f91cde8739473b2376c0de00de706ed038180e000df720f7047e46f781be80898849e08910401423f23a190e88874646ed81bc01bce06f806ff0377c0e0a044c444d2209d0838087a023ca12782474111808f28494091d047e4737a1ce51cec8ddb03780379c1c0c070006fb811e50898889a424a01118247411f90df40704022622269088c087f091d046c091d06ce434106c48413a23e9107c15c60802841c041d823e90ae28701437907228381047c822e048e830d0669853f229bc12fe13aa0802903643780377c0e64103b473b2379c1bee044c444d2223810f6209e1736862c462ba18640c442efe08fc86fa0382011311134888f043f048e85cda18240c082efe17368cba43162315d0c320c3605dfa1884334c11f914fe86fa038201c700e72044c444d218b110fc09bf0247224fc2ac4100111f68f9e03e901025090a86844342869a853fa32e90cfc0cff0cd3040145cda135909aa84b8025c82638131e0bbf4413a399d1bce379a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19666 23761 == pos 8 ||| pos 36 ||| neg 39 ||| neg 42 ||| pos 68 ||| neg 72 ||| neg 100 ||| neg 102 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 36 ||| neg 39 ||| neg 42 ||| pos 68 ||| neg 72 ||| neg 100 ||| neg 102 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19666 23761 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 4 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 4 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 7 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 36 ||| neg 39 ||| neg 42 ||| pos 68 ||| neg 72 ||| neg 100 ||| neg 102 ||| pos 103)) (b8 : f 8 = false) (b36 : f 36 = false) (b39 : f 39 = true) (b42 : f 42 = true) (b68 : f 68 = false) (b72 : f 72 = true) (b100 : f 100 = true) (b102 : f 102 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 72, 79, 85, 136, 145, 201, 205, 206] := by
    by_contra hno
    have : (pos 8 ||| pos 36 ||| neg 39 ||| neg 42 ||| pos 68 ||| neg 72 ||| neg 100 ||| neg 102 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b36 b39 b42 b68 b72 b100 b102 b103

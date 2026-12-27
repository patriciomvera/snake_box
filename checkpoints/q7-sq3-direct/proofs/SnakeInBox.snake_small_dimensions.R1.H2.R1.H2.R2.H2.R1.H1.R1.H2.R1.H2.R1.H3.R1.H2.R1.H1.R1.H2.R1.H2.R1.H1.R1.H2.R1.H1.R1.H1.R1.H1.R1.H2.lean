import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 9329238147))) (.fork (leaf 9866109059) (.fork (leaf 9866141827) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171)))) (.fork (.fork (leaf 12645390409731) (.fork (leaf 39033669476355) (leaf 21442020302851))) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))))) (.fork (.fork (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715))) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541666164743)))))) (.fork (.fork (.fork (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741))) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057)))) (.fork (.fork (leaf 79791760605864921497911300) (.fork (leaf 110512261111943) (leaf 110512261111941))) (.fork (leaf 118480929112868742923075716) (.fork (leaf 118482109704489460334379140) (leaf 118482109776551452888604804))))) (.fork (.fork (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 24740957888517))) (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)) (.fork (leaf 81000834017453136398098442) (.fork (leaf 112710479093893) (leaf 112711552835717)))) (.fork (.fork (leaf 112711552966797) (.fork (leaf 119690002524450360552145028) (leaf 119691183116071077963448452))) (.fork (leaf 119691183188128672001376388) (.fork (leaf 25840603750407) (leaf 43432789794823))))) (.fork (.fork (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))) (.fork (leaf 81605370723245044590043146) (.fork (leaf 96217938911367) (leaf 113810124955783)))) (.fork (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 120294539230241169366663302))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))))) (.fork (.fork (.fork (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46731190509573))) (.fork (leaf 46732801187861) (.fork (leaf 83418980840616371454885892) (leaf 117108525670533)))) (.fork (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788))) (.fork (leaf 122109330011296305306026116) (.fork (leaf 1237015) (leaf 17044108140551))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 84023517546408279781031942))) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159))))) (.fork (.fork (.fork (leaf 13745439023113) (.fork (leaf 48929945346069) (leaf 48932092846101))) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 26))) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378251)))))) (.fork (.fork (.fork (.fork (leaf 2080595979) (.fork (leaf 3959644179) (leaf 3959644171))) (.fork (leaf 6107127819) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 14698127515))) (.fork (leaf 12550660251) (.fork (leaf 12550627475) (leaf 14698111123))))) (.fork (.fork (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397525) (leaf 88521223397517))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506840682651) (leaf 103914386186389)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615255) (leaf 88521357615247))) (.fork (leaf 122606352326811) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))))) (.fork (.fork (.fork (.fork (leaf 53330676293663) (.fork (leaf 53330676293661) (leaf 53330676293657))) (.fork (leaf 125736550106432867944038544) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (.fork (leaf 55528894341157) (leaf 55528357404677))) (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119098552453) (leaf 99517145063557)) (.fork (leaf 99517413499013) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)))) (.fork (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))) (.fork (.fork (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943))) (.fork (leaf 56628003266567) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))))) (.fork (.fork (.fork (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439))) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238)))) (.fork (.fork (leaf 1384489) (.fork (leaf 22542605918217) (leaf 57727112241161))) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))))) (.fork (.fork (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 92919941079177) (.fork (leaf 128104447402149) (leaf 101716168335497)))) (.fork (.fork (leaf 101716168319113) (.fork (leaf 128105521160357) (leaf 128104447385737))) (.fork (leaf 128104984289417) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (leaf 33538124898341) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130304812884139) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 34637770743847) (leaf 25841409253391)))))) (.fork (.fork (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105872015)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033))))) (.fork (.fork (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416605737))) (.fork (leaf 132504104607919) (.fork (leaf 106114751766697) (leaf 132504104607917)))) (.fork (.fork (leaf 132504104607913) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29140480991253) (leaf 33538661720085)) (.fork (leaf 64325524299797) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 99517816152213) (leaf 134702322573477))))) (.fork (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (.fork (leaf 65424767508519) (leaf 34638307680295))) (.fork (leaf 34638307680279) (.fork (leaf 30239992635415) (leaf 34638307581975)))))) (.fork (.fork (.fork (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 105015642841255) (.fork (leaf 105015642841239) (leaf 135802505322675))) (.fork (leaf 135801968418983) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))) (.fork (leaf 132386453901670706190794902) (.fork (leaf 1515577) (leaf 35737953558581)))) (.fork (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185))) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 136902151184553))) (.fork (leaf 132990990575935767857922200) (.fork (leaf 1531963) (leaf 67623924949019))))) (.fork (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))))) (.fork (.fork (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))) (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8657575999) (leaf 4362575929)) (.fork (leaf 4362575921) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))))) (.fork (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))))) (.fork (.fork (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808731320451))))) (.fork (.fork (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 46734412128261))) (.fork (leaf 55530505150469) (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)) (.fork (leaf 112713432342661) (.fork (leaf 117111478853765) (leaf 117111747289221)))) (.fork (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676))) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))))) (.fork (.fork (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 56630687883271)))) (.fork (.fork (leaf 98531217821735768226848834) (.fork (leaf 98531217785703672605851654) (leaf 98531217821732469624815622))) (.fork (leaf 98531217821735768159698950) (.fork (leaf 118211393167559) (leaf 127007486189767)))))) (.fork (.fork (.fork (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927))) (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 118211393151111)))) (.fork (.fork (leaf 127007486173319) (.fork (leaf 137221566992414602499211398) (leaf 1646665))) (.fork (leaf 44535120453701) (.fork (leaf 57729796874311) (leaf 44535120453641))))) (.fork (.fork (.fork (leaf 44535120437257) (.fork (leaf 57730333745221) (leaf 57729796874249))) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)))) (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 119310502125765))) (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 128106595147913))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114912455598217) (leaf 128107668906121)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498))) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 59928820162629))))) (.fork (.fork (.fork (leaf 44535388872717) (.fork (leaf 59929625501773) (leaf 51132727140365))) (.fork (leaf 59928820162573) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676))) (.fork (leaf 100344827939109294114897932) (.fork (leaf 121509793849541) (leaf 130305886871749)))))) (.fork (.fork (.fork (.fork (leaf 112713566560397) (.fork (leaf 121509793849485) (leaf 121509793800333))) (.fork (leaf 130305886822541) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708))) (.fork (leaf 1695823) (.fork (leaf 44535523106831) (leaf 61028331806735))))) (.fork (.fork (.fork (leaf 52232104534087) (.fork (leaf 61029271330891) (leaf 100949364644900102929432590))) (.fork (leaf 100949364644899552838074382) (.fork (leaf 131405666967751) (leaf 114912858267791)))) (.fork (.fork (leaf 131406606508239) (.fork (leaf 131405532717255) (leaf 131406606491851))) (.fork (leaf 122609439694991) (.fork (leaf 131405532717199) (leaf 139639713815582235803861190))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 53331750412365)))) (.fork (.fork (leaf 53331750412361) (.fork (leaf 53331750395977) (leaf 101553901283135817486237712))) (.fork (leaf 114912858317001) (.fork (leaf 132505178595533) (leaf 132505178595529))))) (.fork (.fork (.fork (leaf 132505178579145) (.fork (leaf 102158438020455122562727954) (leaf 102158438020456222074355730))) (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 1744981)))) (.fork (.fork (leaf 51132995625029) (.fork (leaf 64327672045651) (leaf 46734814781461))) (.fork (leaf 64327135158293) (.fork (leaf 64327403610181) (leaf 48933972254741)))))) (.fork (.fork (.fork (.fork (leaf 64327403610133) (.fork (leaf 51132995510293) (leaf 64327672045589))) (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))) (.fork (leaf 134704470319301) (.fork (leaf 117112149942421) (leaf 134705007239381))))) (.fork (.fork (.fork (leaf 119311307415701) (.fork (leaf 134704470204565) (leaf 141453323896930263275028628))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 1761367) (.fork (leaf 65426915254295) (leaf 65427317907539))) (.fork (leaf 52232641470487) (.fork (leaf 65427317907527) (leaf 52232641372183))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65426780905495) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))) (.fork (.fork (leaf 103367511432038939215052822) (.fork (leaf 135804653084887) (leaf 135804116066455))) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))))) (.fork (.fork (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 53332287348821))) (.fork (leaf 53332287348761) (.fork (leaf 53332287332425) (leaf 66526963769429)))) (.fork (.fork (leaf 53332287332377) (.fork (leaf 66526963769417) (leaf 53332287234073))) (.fork (leaf 66526963769369) (.fork (leaf 119311441764553) (leaf 136903762043093)))))) (.fork (.fork (.fork (.fork (leaf 136903762043081) (.fork (leaf 136903762026697) (leaf 142661511833270045606740120))) (.fork (leaf 142662397308512430458568856) (.fork (leaf 142662397308512430458470552) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 138003542139035))) (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 1810525))))) (.fork (.fork (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693)))) (.fork (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717709) (leaf 121510330736797))) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 143871470702081848601313436)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 53332690001999)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903)))) (.fork (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 105785658223678075989245982))) (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699579551))))) (.fork (.fork (.fork (leaf 140202699514015) (.fork (leaf 144476007398866557538582686) (leaf 1843297))) (.fork (leaf 53332690051153) (.fork (leaf 70925010329693) (leaf 70925010280529)))) (.fork (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))))) (.fork (.fork (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))) (.fork (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067))) (.fork (leaf 6913024035) (.fork (leaf 7181459523) (leaf 7718330435))))) (.fork (.fork (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 16309346531))) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 64328209031237))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 64328208785445) (.fork (leaf 107598678076773038304034852) (leaf 1892455)))) (.fork (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311))) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639))))) (.fork (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))))) (.fork (.fork (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286))) (.fork (leaf 1908841) (.fork (leaf 66527500755017) (leaf 66527500754985)))) (.fork (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807751488355205487820872))))) (.fork (.fork (.fork (leaf 108807751488355205487820840) (.fork (leaf 108807456308923179341512744) (leaf 108807751488355205487591464))) (.fork (leaf 108807751488355205353373736) (.fork (leaf 136905372803303) (leaf 132506789404873)))) (.fork (.fork (leaf 132506789404841) (.fork (leaf 128108608430249) (leaf 136905372803273))) (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 147498100627510491568734376) (leaf 1925227)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 68726792429613))) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630988))))) (.fork (.fork (.fork (leaf 110016824881924623630630956) (.fork (leaf 139104396091597) (leaf 139104396091565))) (.fork (leaf 132507057627309) (.fork (leaf 148707174039094307952623788) (leaf 1957999)))) (.fork (.fork (leaf 69826438291503) (.fork (leaf 61029808201775) (leaf 69826438094895))) (.fork (leaf 110621361578709332567834702) (.fork (leaf 110621361578709332567834670) (leaf 140203907735783)))))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759))) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 132507192107241)))) (.fork (.fork (leaf 141303419363565) (.fork (leaf 141303419363561) (leaf 132507192074417))) (.fork (leaf 141303419347177) (.fork (leaf 132507057856689) (leaf 141303419314385))))) (.fork (.fork (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912))) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565))))) (.fork (.fork (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 64328208916533))) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 112434528969722038816768052)))) (.fork (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (leaf 136905641074869) (.fork (leaf 139104664330421) (leaf 151125025727869210456785108)))))) (.fork (.fork (.fork (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (leaf 69826975162455) (.fork (leaf 69826975031351) (leaf 113039213253971786519461942))))) (.fork (.fork (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))) (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 135805189939383)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151729562424653919393988822) (leaf 2039929)) (.fork (leaf 66528440393833) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (leaf 136905775554793) (.fork (leaf 136905775554777) (leaf 152334099125940578825339096))))) (.fork (.fork (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))) (.fork (leaf 8523833459) (.fork (leaf 8255332443) (leaf 8255332411)))))) (.fork (.fork (.fork (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 16846250171)))) (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727731888189))))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245757))) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007))) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243532351))))))) (.fork (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023611969) (leaf 70926889394241))))) (.fork (.fork (.fork (leaf 70926620958785) (.fork (leaf 141304358904001) (leaf 141304224686273))) (.fork (leaf 141303956250817) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))))) (.fork (.fork (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717))) (.fork (leaf 4210951) (.fork (leaf 4227337) (leaf 4276489)))) (.fork (.fork (leaf 4309257) (.fork (leaf 4243725) (leaf 4210959))) (.fork (leaf 4260111) (.fork (leaf 4227349) (leaf 4243733))))) (.fork (.fork (.fork (leaf 4276501) (.fork (leaf 4342037) (leaf 4210967))) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4292893) (.fork (leaf 4325661) (leaf 4342045)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517))))) (.fork (.fork (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))))) (.fork (.fork (.fork (.fork (leaf 4292909) (.fork (leaf 4309293) (leaf 4358445))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4210995)))) (.fork (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4358453))))) (.fork (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227389))) (.fork (leaf 4243773) (.fork (leaf 4292925) (leaf 4211007)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405))))) (.fork (.fork (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325))) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027))) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413)))))) (.fork (.fork (.fork (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4342101))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567)))) (.fork (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039))) (.fork (leaf 4260191) (.fork (leaf 4292959) (leaf 4227425))))) (.fork (.fork (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4342113))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227429))) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227433)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260201) (leaf 4276585)) (.fork (leaf 4309353) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227445))) (.fork (leaf 4243829) (.fork (leaf 4276597) (leaf 4358517))))) (.fork (.fork (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))))) (.fork (.fork (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989))) (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4211071)))) (.fork (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4407687)))) (.fork (.fork (leaf 4456839) (.fork (leaf 4424073) (leaf 4473225))) (.fork (leaf 4505993) (.fork (leaf 4424077) (leaf 4440461))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4538779))) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4407711))))) (.fork (.fork (.fork (leaf 4456863) (.fork (leaf 4424097) (leaf 4489633))) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))))) (.fork (.fork (.fork (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4440491))) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4473267))))) (.fork (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4522423) (.fork (leaf 4555191) (leaf 4473273))) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4407743)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456895) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4407751))) (.fork (leaf 4456903) (.fork (leaf 4424137) (leaf 4456905))))) (.fork (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059)))) (.fork (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4407763)))))) (.fork (.fork (.fork (.fork (leaf 4440531) (.fork (leaf 4522451) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (.fork (leaf 4538839) (leaf 4424153))) (.fork (leaf 4456921) (.fork (leaf 4473305) (leaf 4440541))))) (.fork (.fork (.fork (leaf 4407775) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4473319))) (.fork (leaf 4506087) (.fork (leaf 4424169) (leaf 4424173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440557) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))) (.fork (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4456951))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4522489) (.fork (leaf 4407803) (leaf 4440571))) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807))) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 9663807499)))))) (.fork (.fork (.fork (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11677319179))) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214951990))))) (.fork (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1138755)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))) (.fork (leaf 13691347020) (.fork (leaf 14227767307) (leaf 14228217940)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362435670) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 876555) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 9663832080)))) (.fork (.fork (leaf 9866182672) (.fork (leaf 9663963152) (leaf 10939924496))) (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 95667175669776)))))) (.fork (.fork (.fork (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760))) (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144)))) (.fork (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 116557896908816))) (.fork (leaf 117657408552976) (.fork (leaf 9664421904) (leaf 14698020880))))) (.fork (.fork (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 131951059927056))) (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 136349106503696)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 11274616851))) (.fork (leaf 11275493416) (.fork (leaf 12080021523) (leaf 12080799796))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))))) (.fork (.fork (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362001427))) (.fork (leaf 14362501206) (.fork (leaf 745491) (leaf 1794067)))) (.fork (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))))) (.fork (.fork (.fork (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 11544059948) (.fork (leaf 11678277678) (leaf 12080021539))))) (.fork (.fork (.fork (leaf 12080930868) (.fork (leaf 12215148598) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 13691543628) (leaf 14227767331))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14228414548) (leaf 14362001443)) (.fork (leaf 14362632278) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 876579))) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))))) (.fork (.fork (.fork (leaf 16107044899) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 98967321215016))) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))))) (.fork (.fork (.fork (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 116559507521576))) (.fork (leaf 117659019165736) (.fork (leaf 11275034664) (leaf 14698217512)))) (.fork (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816))) (.fork (leaf 11275231272) (.fork (leaf 136350717116456) (leaf 12550766636))))) (.fork (.fork (.fork (leaf 13087637548) (.fork (leaf 112161729380396) (leaf 116559775957036))) (.fork (leaf 117659287601196) (.fork (leaf 15771992108) (leaf 11543666732)))) (.fork (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 12550783022))) (.fork (leaf 13087653934) (.fork (leaf 116559910174766) (leaf 117659421818926))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772008494) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 13087703092))) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 116560312827956))))) (.fork (.fork (.fork (leaf 117659824472116) (.fork (leaf 12080472116) (leaf 15772057652))) (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566))) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046)))))) (.fork (.fork (.fork (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 12214689846))) (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950)))) (.fork (.fork (leaf 136351656640566) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13691740236))))) (.fork (.fork (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 14362828886))) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 876603)))) (.fork (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923))) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532019) (leaf 16643981371)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13691805772)))) (.fork (.fork (leaf 14228676692) (.fork (leaf 14362894422) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))))) (.fork (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107724912))) (.fork (leaf 942147) (.fork (leaf 1597555) (leaf 16644595832)))) (.fork (.fork (leaf 112163608428616) (.fork (leaf 116561655005256) (leaf 117661166649416))) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 13422649416)))))) (.fork (.fork (.fork (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 116561923440716) (leaf 13690953804)))) (.fork (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 131955086458956))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 117661971955796))))) (.fork (.fork (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 14227955796))) (.fork (leaf 15772319828) (.fork (leaf 14228021332) (leaf 16309190740)))) (.fork (.fork (leaf 136353669906516) (.fork (leaf 14362042454) (leaf 14698594390))) (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 14362239062))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309207126) (leaf 136353804124246)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))) (.fork (.fork (leaf 16107044955) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 16643981403) (leaf 16107044971))))) (.fork (.fork (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235))) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552)))) (.fork (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 37850546188) (leaf 37984780302)))))) (.fork (.fork (.fork (.fork (leaf 38387613732) (.fork (leaf 38790381618) (leaf 39058980934))) (.fork (leaf 39193231434) (.fork (leaf 39595999320) (leaf 5046837)))) (.fork (.fork (leaf 42149421623) (.fork (leaf 5227125) (leaf 5309055))) (.fork (leaf 5390985) (.fork (leaf 44297167421) (leaf 5472915))))) (.fork (.fork (.fork (leaf 5489301) (.fork (leaf 5554845) (leaf 5571231))) (.fork (leaf 46310679107) (.fork (leaf 5653161) (leaf 5735091)))) (.fork (.fork (leaf 47787254343) (.fork (leaf 48592659017) (leaf 6013653))) (.fork (leaf 6095583) (.fork (leaf 6103631) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x14d6d0b5c0e9a075303a8c1ffe5bac07eb81f901f9f6de61d5e075805cfa325db4a8535b433416de90c380c3a064f03a3c1d240ee3077301e280f800fd3064d819381f6cdb7407d1a248c0a025b4e0d202364d0d948d9643662335c19b4066e06710335819f60d6b0364035a81ae40cfa25e6969e9627a335620c18161017349b0b17170eae29ada248c0a020e97072fdb72875382aaed5f43ad81d3621a2432623abcb6ce8ca7074596ba0b68084b4b67d5b65425a5b40adaa96d6909b85b606da58e7aad2a03a9cb67c8ec707b9369e07b7569501d4e0790439a03c7ad9156d38b6a00734078f16bf8791413700e616d32a6b68668a6cf0752b67d0aab10d123abc09b807302d2a03a9cb67c8ec707bd169f87b956c3515576caeb6625b33075914d6d0c8206682d9ab6bc9ae5167861d9e5ad40f99535b4334573aad2a03a9c15560eab475901d32d5ec3ffcb4a80ea72d9003cad1e4e0734078f03ca80ebc5abe1e47535b433415c744344d35b4320819a01d5e5b164567535383981038c0ea45ae8075914d6d0c8206682d245af7a9ada19040cd057212d83b6bf439a43a6c1ffe5afd0795a1e411e448f27078f03ca8b5d16b120ea8d35b433415c9d10ce0b067d895a54075381f311d9e5abf1f4d5a5429ada19040cd00ea72bf036968160c079043b354b5a9ada26bc09b80501075b03ac8b4a8535b4320819a01d4e074c28bda47941d56d71d2d4222b38b5905abc0ea95a5429ada19040cd00ea7055582d68a6ce0f226a69b5bdc160d5cf6a6b6866805ad15c8ebcc54d6d0c82066805ad02c3ad2443a8c0eb00eae03ad03a681cbe0e9729adb69f5135e0a620296014b809b809b7026d0140412460ea6032636950a6b686410334047946d9ed17b6b8e947600eac875045af16a0080d685f2080ca38c91c66871a46d5836b80db00e0e03960389c0e5c072a2d4222b380a8232d2032a232e8abb0da5429ada19a010bc0abfaee5535b4320819a0a6a63aaa160c0588b4d90758075303ab80eb569e2a6b686682f075a6d456701620a6b6864108f281d48a6b6864103340248ecf0c2c3ed34d4d6d0cd0537381c709232d2d96978b4a8535b4320819a00e9c875205ff1509eb9cd4d6d0cd00500ae7d05aea6b75a5429ada19040cd00ace02c457eb858b816b0b49e86680527535a875183ab8b48a89f6029208689b48eeaea159d678e0c8209ffae4b0923074b83ad80eb40e9a29ad219040eb05a0e45830397c1d4c59752ca481d481d3621a2475901cc0a2f60ea72d0822b38a6b8859c03a721d301d5e0b9328ca95ce9b3d834c7088f9683c0ea08c4e022c1679c1d448a060260a130912bc04ae1175a40381c648dab0375038381c5605b2958b59e21d550504a8a30ea62cfa03ffc1cbe557a28bd968050e740ec7077b83dac1ef455aa0f7d0e9b07ff83acd481459f84200a207c1d1659e00e7d0eb22cf916780b3e63c8a1cbf6526b3e1534e1ed659ed1f0f046e447703b3d161d678e1bb68dde46d581b601c652e3618d608c703222cd6446bc3a681d4c0ea7028095fad162e597d442f16634b3ac8aab28b4132daa6941d510802846e6cc81671d0878087a2ce69652439a4174117fc55b22bcf02edd0c20fc6e0802846e45cfa1741b33688a304531667109680bfe2caa26d54ab6459a0463182f280c84560742ef02edd0c200a9f2cd79666875fc19310a08593c4390a1c891b560dae038e037cc1c940be3425d013a909d08cb318bf05d068cc1581d178e2edeb2921d7a223f652aa220845820a7819e919ec8cd7066d0349c0d2c09bb13970db36a2ca1b6a8dc411b90c9885b605b703a1c1db4597e07cf3652d0ba0911f436b236cd1b5c06dab2350aabb2f159562cb823a1c1db40f9e6cbb145a0793d534db2e4596825e6d954855982f99968d579db2ce84b4039801d51acfa391b65e6b65845cfc2e7db2ae858425c522acc979a8cd6466da19c119ae066e06710364c0d9c0d7a2ab98c8baca48790aca6a2ffaca546d5436ae0c8a4645a6d210c480c4e664507302c9ed94aaca48f2783a730210a382124b0daa855d90cf48cd7035d0366846a051f90dab9b4883a659338619a30d914b610064729236ac1be407240b1189d3823721931b2488b6e0a7615d34a8b255b22c881512d14bc0a5f05290295c8397521a08dc85d04326364610dac8db36a2ca36b80db405b6070f038debf1411b90c98d8d245b5853b0ae9a55b22c87a141118c410050ba0864c45c9963ad0c145360452f8295c8396589a4d37b385d1b5607224723237881ca40dae036c01bd01c5c05b26c6a22b8c0a840abb05dba266d099c841044c52308834b8d21045bf14e782e83638114be10064260a39491b560bb7437502f88b1022b1eb1348dab0729044f50e448e46514fa36b80db00dd6071716204158e8b9335f15860452f0297c14a40a57028202818986c58a24719238cd0e348dab06d701b600dc406e60375038381c5607210374037681b94072a0d37830dd186c8eaf0200a11b90c98bdb95ff60307c198e58a542a1015c8082084a4022f100080980890666b754c70563a6bf68fc5619829d841cb2c4d236ac1ca458944a24113d837501c8434de1b976c4095fb8feac2e4c1b6e0e1f0713039480b14113d439123919453e8dae036c037581c940e5a0717016c9b0f41ad84200a17410a840bb742082129012be13020802846e42e8219310c143f0d4573220e808880abb0208223cd176e863002330257c0cb8042e432a231edecbc11b90c9885b60814a1c851b575f9608dc864c6c212fbe5b0aa117469b02376d0b6c0dab2a6858198200a11b90c988e324719a1c691b560dae036c0376c1c3c072a0260a1309200c84a002db010410aa12e6aaffe5821471921c691b5606d806df01ba81bb60e0e039081ca8098284c26bf6a100508dc854202082129181725828061ba2ba9200c88eb1115046e4326353010b6c29ef610a8331c61b560651b5606ea06ed81309a2d404a442a154c78200a11b90ba0864c43871603d0a840bb742083602605cc11b90ba0864c4573a2eddb00ed74d42db57e18200a1741098284c26b8902f880be0041ca42105d04386238691c368dab06d701b601c6406ee070781c881bae04c268b501291176e85422bf50ac78563a875aa63c3abebf04174117c405ee08572297c61b417410e1c0e3205dba2a7ea6455e700e6057a303a735bd10e980eab43aa35bdc72368ab32be315f2d0c143ef242220221c59300e9f5681ab4569b0c3a79af8257a56ba6956c9befc1410140c07504751345a6b25417f05a728e324719a1c691b560dae036c036d80dec0dca0379011b91d3c84c42bd2a30984d5c851c28a5a135974f08976044d02a1c11e688b70443083f874fa509ab8441d3917fc0eab43a61516aba8c1c399b54387a0968575742f901cc2bcbd580eaf1d5d552032c2190719238cd0e348dab06d701b601bce072c071381cb80e54074c0200a19311d56d751442f01584157e571d28ec01d590ea0b2d2032a232e8aee40e9e43050287c31deb8020a10a21488814236d173e89b319b20ce6183c0514a0f2487e790cdc08da423622ec914360cfe069d822f837508a4f4a10907401a2e890a066f823991b2e047c3f2b14ec2baa15c9c3aa55c741d56d11a0ead05412ba5a2ff829d952b61bb694509e6f074e69ac35d1429d811382b8e875682f9040651c648dab070715c50abb01d5aae3c3aaa0e9cd739075534d9c3aa42aac17fc34c70755b195114be0cd30803239490e548dab036c0376c0e42071a08ba0de7d71342c1aa6955be09733534609f804fea84b05842ad4511b85671502516154dd2a6b8d1842b8a28d410d748d7a466b833880cf40670a23957110925c438885805d0866b2336d0ce08cd70337033881b2606ce06bd519aab6821d481d360fff2b7da3e3c1f240f936a6921610996cd6db2b774bcd839803ffcadea3ace0b09534a10bc391baae90eb2ade75574abcf0eaf2a1ea1610adb6564a464ba335919b68670466b819b819c40d1e034e01ad01b160d93067f01b381af45612188f8322d0cace21a142c333165e6a2accac3c13f9588b8cd10145e0c8a68ab0c8b864bb5a851b348d9b43672335c19b4066e034e035181ade0d8b06c9834c80d4406b606c90336c0d280d7705cf22e69623e058406452322d0cbc563902002236d173e8b8b45170242c149e8a1b050b018b113740ba205df831c913c4895302a70205908642adeac8054d242c2159f111b68c97428f0286814360a1606512a380623e1e2145c502e691ade86b846b92335c19b4066e066b01a200d2406c6067b83658979a3a6642362319c19760632045f81211d2b42acdc8dccd10acf093f94517d64885cfa325d979a332406452322dac9e0ca24623861dd17a40bd305e7159641734d66105c5acd4466a60a2e02362269942ae19ea1ad686b6466b833681a7c0d46033f099e8b8cc10010d708d72466d019b81a7e0cf706a3823694c345c66192e8a2f032f0293d2a062e6aa9a4cbcd72370cd6433624fe519ae0cda0517035bc0d6d01caac3c51a12b18a1478145e562642e0d637a5e68cc9221c558d4979accd6623e8be6125a22acd8f0c325dac468a1a050d8328955a20c6605cd358511ae49509a3310b9a59a6158806b7c293d6236069c466b81aea8cdc2e7d19ac8670466b833881b260d7a188f8cea43f3e322a173eaad9192f08db45cfacea50bb805de28cc292384b6c88e6450d828b89fcc2e7d1ffe0bb24aa40bf2846da2e7d192e8cd643362336d0ce0c084066b833680cdc0ce2034e035bc1b160d93035b01b381af4235019d48322d19148bb2623590dc40c6425530c5907300759014040e99578a96654566abb689b702bb145ed1d3cd5a80925c137aae43534c0be5575a153c0b5e158d54d203a721d51ab5055a00925840651d56c4380719215040eac8dab05af14588200a1741ab688a66029b029b80ec8077c07b583e381f1e55bb2a048f878587156d9158e8e0e6ab9070887c3350ce88641cc00e9956ae1c64871a46d581b600e42072a080322a183a955a9aa6b0f1e8757d59d866b2336d0ce08cd70337033881ade0d93aaf1408428e08f6c2ac6d565c1d5c0ea6074d03a5ca9a41d521556559447575575875303ab81d2e55880755af6c07d435632249655da1d34074e506994704abb555e80e9c8e9a207183aa929d8113803ab2e1ec9998d18403370336c41a7063e159c0e9aa81306ce06bd08d42a1443a5ea5c4217aab6547e603a436ac0db00e52072304018161cccbe192e8fff2ab021870193c0c9f074783a481dcc0fd307eba1372a6b43ffcaa8484be02d7155610e700f7b45ff54e387ff955380fd80746074703b880fd05115488fa400610f42ff8aa94843825928e7a872f9551d964a1d9aaa8acb250fa5554347e354e9aa6bd4d687ff953d8a9f855272a9ca3b181ef68f7f026e5522aa99a3ae81d94076c076f15350767c16b81d4c517b2a90a3f481ffe0748078983f2c0fd88fae68be53f7850701de81ed40f7603de54d582d703a8c080088db4753154610810047203a21502473dd53fd1556111f46d5236bd1b668dab036c01b680e42072a071b95411aa0c860103c303f18a7ee3eaaa9ac900821ab0fff03c401f901f9e54051f573a9c28839534e88ac399c1ce60e77074303a28a9a81cfa0ea405ae072f8868909b854df2a741538916ce0e8603b603f2ca8b44ba80f9d0e73076301ee81efe545a259287b6839803ad80e99535a1d160edf2a6c236a91b5607210587169a888fd10785ff510783a954d387b7a16baa04c3abea5c41404155750e60e188e1a46d5836b80e1c0e3203770383c89dc184057fc10050dd4070c057322b9d0c14041c094904015f6ea128443ac0e334208236b810af281e1d4c54b542d75358aa1f01d68a9628668a6b15358432083a680eb1529ea8968a5f1150a1c851b560e327e2354a5456753f7aa2a1516ca8ac8a5e052f8294814ae05040503150dd1d54c88702c4053b09e6e41cb07513521c1d56913802a081d59158ebea846358231c0a8c066e03570359d9fb42c5c080285d045c988a850e428722472328a7d1b560dae036c037881bd6070e071901c701ca40e5b06e3037381bac06f40725039681c5c05b2454f04780158e8542020822edd0c60095f03080fd810980993705a50129113140aff42b8099b842f5458888fa5656443d2d3521d0447e1d54d45345ff543883aa3038ea26549ad842a232210eb2eab886ac53b0698e3f0a4803308541ca4872a46d581b600dd40ddb038d0130922e8fbf21556075a03ac14d610cd150dea8672f3a0eb40754474d12f390a020cd6466da19c119ae066e0671035bc1b2606ce06bd0c47ca242322e223e95958cad040142e821931a21c84960497024bc1dee0f0a078783c581de487784775a13700bfc097f46eda1bb91b560dae06fb039481be6540a032a228d9c01c2889573d4d9ca80a8e6603ae53f487ff94fdc0e8c077029ba85ac02c423ac621cb14d5d2c80d1942666308869e454fcd08700e6329bad3efa9b9a12d009b8539ca7a716b00b108eb18872c53574b203465099988d6f435c219b819ae0cda06b381b0419d60cfb06a58355819d406a806d101404a73a85b8028088d25a76d4daaa7a20e5fa6b951350b28814041cbe3ac621cb05901a3284ccc46b7a1ae10cdc0cd7066d0359c0d820ceb067d8352c1aac0cea035403688a73a85b829b53063da75885c12065a1890a31ab3ec028f014389daa4e32a1f10400446da2b2c9e324e90040b2211c084408d7422b0239908800b86056ba2c6c2d1517d20c7c100111b6844e044f0227c1144076203b203b5c0edc0772020303b2d17fc050129c083b4d11ae8cf74337035c8161e34c705cf2447c0b7034590ed10c97446ba19e919eeba3c066b819b80d4206b206cd035c8a26543fea3474d5ea2861e421cbe536b42ce01404a6d88ebb617f466ca8d1874e874bd35c82dc145ada2ce2e7a1cbe535b474b81d681d5c0ea3a34f2d391a38944611bb6945098650668a6af0923074d88689a21c3ade0c8205ae10d123a6c0e98046e6991226bc14c4052c029703ac809b809b7026d01cc00e9c8500075381d591d6c0752075783a7d124651435b32b469ca3d60c460755a2d78161e0a9e2036a406518560c2e0719238cd0e348dab06d701b600e580e1e06e5038580e54056621e822bfd7523445e0a02092328d383abc1d4e530042dc147ac0eac8eb6039801d481d64075443a734b21a32a0a5f0503014101d448750422c14599189c0b0628e402a78698e42c329058447c16568538158f52f6442f01d591d6c0752075901d511d56c65c610cb45983a903ac81d6c046e696881cc0a5aad14368ec01d591d568750458782a7889768b5e052b0296c14be0a63210c0401928acc2245a680394d1174045c06d70440911e6ad0d0374311c83c823c8da5908a5f8cb904b428ca81cc0a590d220052f814100ea8c6539bb1074e420022e7d192ed195294822c1c248cd12021cb058842d603ac606b7a1ae11d4e0eb603aa2335c19b40cf3067d8349c1aac0d9a06d381a040d2c0da228fb81d41a52e85b80abb345ada4028bcb05e5017900c88862406512ebd9170e1dea028b02bcd9fea842111970eab632b318a1200c885e03952419e10ac3a9c1d6c0400691fa2c5c0b70526345830d31c0eac8754488f82a78a4d60750462701160a390527728882235da4ea0422040b2535c21a419e9a39833da080084140595a357d1ac6d20b066b833881a4e0d2fa29942151191043551c648dab28fb2376c0942130a080088db45cfb0e582c4216b01d63145ad173c8d6f435c255f919ae0cda067d81a101a960d5b035401ac015961165206793a401764881645e50108808420644446ba189008ac08e64b2a877a8244548c9a440522d21cb0236908a83ab443ab23aad153c0b5e2329a296e112548ada44043961d63148b1a4261d5aa4465b9a0f5087a647a7a2d7817fc0b0f0a2b2d31c88fccbbd0be4521a45830d31c0eac8eab43aa2447da2cc1d59a4263ad545878d31c223e34599bb1085e1d67ad164755c10051b54071c02082257c5f1c357d0d608d62466b833680cdc0d9a03650368ca2821912173e8b0726a792ed02c4216b02066245968c3c5a9464bc259c260546de889d47b51b560e320729040182d42914d03912daa8563c1c101c1d38ea0b70408428e08492c2aec9b55033d233d919ae0cda06ad81ae80d60116511a81468819148c8b431233ada1b5a492d19ac8cdb43382335c0cdc0ce206c981b381af42350a3530cd7066d0356c0d61470a0d7486bc466b8337c1abe0d5e08b28594864ba33f919fe866e0671145116aaad12446cf96a3871b9019846da2e7d192ec4ea0473318101914864468cc0312817648ca242f201461d744322986e2322e1614517c44918eb1a5e6c14028cbc312e8a1433ed19fc8cd703370364c1aee311f0645311ac645d19405cfd46102115461a17fc1d521b348d9f466b833881ade0cff0845164085cfa325d0c888c8b45e50319a596d033c5d9492d046a144b219fc8cff4337033881aee355568a22367e235c2c2a8bcc3ffc228e3acea2ea108a206da588588fc2e7d19f68cfe466b819b81a8c0cdb06bb858bc623eebc60b710332843cfb766212335a17dd45622a1235ca16ae0c4e02dc090342d60064445cf235bd0d708cd7066d036681b454506989e96c281084b3298f3066c466da19c119b4066e0671036480d9c0d7a21b88c6f84dd94da828e1f62835d235e919ae0ce203380492d52e435de8934eda689c429e859342e7d192ec37106350319c17648ca242dd01432331544c51cbe0e97a2150c9746c9a591c6cb459045cf41cf01d963ac6092592c943aa45ac0692496404645235bd210511ae1b2c235019150b9f46bb901d1aaad08706454339919ce8cd703373aeb8925c18fa59923e282a08161a053426da88b42e38479c45cc260c3ffc964a3e8a09fc46a90896477d822c013f846d419a81d4f44221f0ccbcd7d453ac625994cad87595106a59287d0a69c22aac17f60eaf075b1386c1d2f43f2173e8b465b4985a2872f83ab81d460e9aa1eb08db447321185562d3fec9cf4508543a901d68161e0758039801d301d4c50e444fb027fc09f804fe08a392a5c3a743ffc36d6157e0ac481d59465c23275f56219e919ec8cf7466b833680cdc06720675833ec0d080688035d036681b4e0cea0340834380d600da206ad142f4228e074e450585bcd159c05b828182d31c0b80111f9efd0400446da2e7d192e8fff284f82c2d0b820b9a67ec22dc816e60aee05778328911cc85181d74218d8814684480447831b81764858c040b2255c09381b295de8844282002236d173e8c9742dc02c1c913450305b3aa2e180b8408e646512143871120c521c4502ec9102c893e046302548152e1b284427a26c822541d590eb4075803a601d48a0dc8a0b026e141e80e6048bc9aa10b062071a1cc01d56c3960a9982d88746cb8bb0a0f03a893fad217aa0d889ff0e9d074e681a83a9871c05065458311a22071d40c90b820b8602e10100111b68b9f464ba3ffc1d568b622804a281c14140ea244638e2ed0cf48cf6467bae1ed19ae0cda0337017280ea08cd60339033ac19f606ba06cd01a041b440d5a23d8a239919448b0b44d9022ac6cd0c8650225018a0102c8bb244a7c88184d7826dc1d4d367aa0500ea61c7002e691ade8d72466b819b819ac0cfb853950234463922f0a0128a071d45040045cfa11b10cf48cf7466b819b819f606a106ad81ac81b340d720896092b9a0228534053585a285cfa2c48168c85a245e901518917850081bd00eab8200228280ea0c7b1451f93ff9160e0b76054d22129562c3aad1d54854184dd085e2797a2c180ea4073003a64fed846da33ec1b3408e64896011581734944611af4fea245e13cb8755c16b09fb289f605058281c14140ea603ab21d4108b0074e4925a335919ae067a046ba231c75153f5c3ab53cc446dc15d80eb00ea603ad13e390b704f9127e42492d19ac8cdb466b819b81ade06ce9eab040048a381d39698e4bba074f33ecd19ae0d6f05cd2148014940526089633d291b368461066d13cd51a14042191050400446da2e7d19f6068406a5836681596112c05cd21ae11ae48cda033701a040d5006c6067b93a509dba08e6474fa1184145c04885567a10849ea8841204130105009fc36ae5c400adb82e002e180b853e1e1ffe0b0b475521ab119ae0cd6270e20d3846da325d159c4f72466b819e80d000d5f27b18451c0e9cb4c725dd045151d3c8e32674a036ac55a2872106554f64864ba33581b34124b06512451c0e9c8caa1a6392ee8228a8e3246d581c846f3e30de13fe124b466da19b819fc06ce04732328908ac050e046ba11f90b3c0568164f112c1735040046b7a35c919ae066e066b033ac19ee08166717089382002236d0a400a46089624fe41b348d9f466b833880cf40680067f8239908ac4073446ba10480844205a1bb694527af304004673019e89c5a10d216e618594b7b0ea69e570b0f1bd13218df9541d689ce28ace273ea16b00b704f230587cf2188a3a1d6217f41d60758c4396092581d391416075203a64ef982002236d9d2e3eac5f54235bd0d70ceef03370335c19b40d67067d834680d020d1f06d10261c9d284e46047322059170c046102108211c558a85a2451f077a911ae858e67d9073003ab33aec0e9ca14225dd03a799dba0e9f674c2100111b68d6f435c2335c19b40cfb06a581a040d500acb274a13a4011cc881645c30118408433a4e287cc615119103a897b0c075044638116046bc100111b6bea84b20219b81ade86b846b10335c19b40cfb068d01a480d500d8704c313a08102c84210211021189d7a08d7422b4e968523828f826841001192e85c1119ab353c71a43da806b7a1ae119ae0cda068d035580d6406c406cd01a041a3e06a806c3836889d364e82040b21084108e0422270fa2bcd2470ce93460dcb34820033a399c733a2e7d588a4a9cdf08e645c34e93843fc073846da2399145cab16080084129c31098727241391840b4100111b684d8258aa104810fe08164473228b8aae41001173e8c9747ff8104a71241d480eb04e7942d507569d630492c228e074c039803aad0e9c8b628cc340e303a94e57820023338199e05200523044b11b348d9b466b833681ade0d0a272f22e5855a2aae5422b3ae282002173122f4846102442235d0842e2f69c58ce5048a3a1d590eb00b532598924b83ac016b0966220d34505885080e60074c9c7704004210ce1f82002236d082408260413901cc11cc8461046ba291c0a42263e7e143aaa15162b1e080088db421081120102c88e6420940738200210841124881642308209846bd389d0a5c0eaa4755a2d8a58843aad16c44db31d550826020a015b916568bbe215b040045cfa211e64141371f85c16700b6007529c2d041415af229f34df4d80425a13815135e052e04db8fc981d460e9a075301d681cbe0e97074f21d601d5c4d3b94130e9a0753136c913ec0a52050503a5c9a8e0ea326ea137bd1d0c076c07d3a162046f648871ff921005153c426e441b3fd6a6f222c181d54bfe1201183ffc1d568750422c023692dea33de9bac0e5f26ee01f580fa80fa647a7216b1f46416207fc2075a03ac03aad7d181d421d54858880470ace03ad03ab89b9c873003a6469d872f81d411d5685b803ac136d50b5804580abf0562411b48b9a433d233d919ae0cda06ad81a040d60116502ca22c9d18a4056823c0165582d605625ec448dec8d64fc989a740730074b81d681d5c09ff03a64da686d5836b80e420e532d430ea303ac03aa91cbe4d9d269d91a742988564e943a3a7a08028b0605838874543d00a9e1f9422178290c0538041b0104110a649a603a82dddc0c9894c40755b1aa42b12157e02dc11e757b288b9a4d8a24615832c40aa1d344d7d426e4d79875d81e581e3e0f269aab0a0b269d135bc9ae48e63073b83a1a6abc3a989ab0844e9a730b9f464ba30e80c3c0c3e074903b980facc66026a183ed99a8a0f56427f016e00b580458079ba1651142c0d6344e523388697c3aba6a9c39cc1d1535460f1c07949aa3075807518397e6a541d3253bc357d0d608cd7066d01ae1f6dd35080e9807309a8d085e28ad4d390e9d4b2b088fb8a88ab7cb2184d7814b8136e04dc1f9303c699648885e23df0588470b0b0f94ef4c9e1c54932cc997c885e08a383ad81d2e07520757934b10bfc1d3a080288db42372325d0eb4074e4505933951146045204530229c1cc40eba076303b280ed80ede03b323b4999968b0a02c202abc160c4b944767a2d7c7e2c3c80197001da90984cbcd475fa126019ac866c466da337909fc0cd7066d019b819be067a06958359819fc06ce06950357816244ced42e102e18194488e64287022ac11ae89c7446389bb82d0a168918c608c702340192113760c4613970a0b072f81cc01d568eae2667a2c186f408b5f03aa22c281d4c0758074d03a8c0eac8eaa5150a1c851b560e320729397487530397c99961d3a0d9d2ef61d460eab43aa21d6075a08e9a25e6a336d9952066e1ffb01b38977a1d5a0ea88e9703ad0397c228e0eaf03a912c95160c0b0a02c23358a65081d5110ce0e9703ad0397e592ccfb5481a052611a6c0db866b2336d19ae066e06b7833f80d9c239a6db70b0603aa22c2a61bc2c5c1d6c4c4e42f9017f81d46075a2644a2d9c0e840ed7078381f181f8e0f9e4793a2d5810ce4c7945250149a0e1c3a5c1cbe07582635214981d5c4c7e0ea904220579a1691179c596216ac0ea603a72219c1d344c4f26360902857f84b3125de0fa710d748d77466b819b81ade0cfe49730b0a05394bcc83a7216b098c487ce65e521610160c0b0a97330754662da26dc1d4c0867074d12875b67c3a981d34086702002cfb4989e240a25c512cc4977824d32597bef182c223e2a61d226bc09b8075445ab03a8c1d2e075a072f83ab80eb04c3e45830161016144b990e9d4b31074d03a98979afb2a974a8b520757cc3382c24b9982e82376d7e34377a985a1d521bb68dde46d581b601c6445f297b08b060585016100eb40e97072f9308c57f8075266b1085e02ac03a8c1d5c0ea603ac1306d09692e320e9c8e9a0200a236d08dc8b930505885080ea4073025f5a228c08a408a6045383b3d4542bc8007232cb800db04bcd475fa38b819ac8cdb466f2116009fc0b63466b819b819be059c033d0357c19fc0d5e08b28235d164e8b2a45b98311811ccb1254230031e83b0c3aa97e2c4bba1150a42b91d3c872165e6a36ac1c6437df1f6e88bac1d3e87505ec303a8909b00a1671794bb94507039c80ec4077a07b503dd80f7807c0259892c95789c10029778240d469f0ed6078303e2c1f94239a4793235bd1ae48cd70337033580d740d479747112c7d510d464a20109a96f9461aa5d401d6897548e5f074bcbb286adb0380357410c808600ea6020023a68102c87580751cb31874b8397df5e41d041dac0fca97490eae97433ade7d8b239225993e9ca5c422c180b5807544585016101d5f2e6210ae160210ceaff2971884b4050581d4866b0a272042f042d196708dab036c03949c9b52e2910ce1d3a57f80f1e839b075a02d612d8c1d2e4b6725bf239881dbc076665b9cb25872f92dd1173e8c9745d7019400f780f9f43ca2219df32d2d356f844b3125b681f080f208efb249704004219010c010ce0eea078f8816850592d6510bc0e5f969b040043a103b5c1e0e07ba03e303f1c1f3cbed06598bc4ea5a601d601cbe0ea3259881001969a87544219010c01d4c0e9a102d3ec50ea90400446da2278114408e203b103b6c1d96cb42259e0ece82dc029c84a2e8b274896242086afc2c387e2c22721e404b3686ef0393c215cb7dd0ba10ca24287388999e08400866da902df50cfaa150e0fade1944b88917650daa48510538990d88dab063990cb85adbede855592c59161e868a9638231846eda377d1b572c461b548daf46d581b600e4c072a436b4b131d6f1246481893a189d712c3d0d14480e4404fca889bc10050ba0866a2572a1258125c092f077b83c281e1e0f160775a13701416097f4377237791bbe8dae036c036c81be60720072301ca0186ebf16032623bf9182c8cb606590325913a40b5202d802d880ef0878243c0213f871c12aee1d4e05d0432632ac90c040c06060383a2c1dbe0f2a430c21370141607214391239191b560dae036c036a80e1c0dd6070d037780e10111f08572130995720faa6562afb52560c10050ac88aca50eb310885a9016c016c448ca07df21f69465c157e9135040148b132ac51576054202082215c2c0c3ada556c15911594a1d602a104a4a548a27d809fc04fc075781d300e60114703a732a5d1e948f5b654ea447d1b548dab6f4d21420892237790db00dd30703111c9a638447c0ea08ea2519105a7886ad29fd1d0e0eda0793a137014164a8842d605626543cfc387d9455f8950685b025378fbb90f40447c94de4a081f77074c251e01d48947e073008a3929d00e9c8a0b10e8a87a088fc16c016c40eab4abf01d59080088db45cfa325d1ffe232e1f5628c70464ec89a033d233d919ee8cd7066d019b819f60684035901ae81b3406be069d83568161685c105cd22dc816e60ca2447321184547625bd4527a555015de0aee040b26c710b448636058d016301764893b0d36a2638d94c2d480b5805aa945b05200523044b127f20d9a46cfa335c19c4067a067f9063c94508b5202d601d480e60075643a723aad09b91982919448864ac4814b809b80f23478f01cd00f2490d41f954936825a01d489432c7b043450eb76504a27d814144a10242e83ffc1f44c9c90f4d0aab07ff9283094141eaa142c49a890c949c90ea10eaf940d3f2623df0e1e0b01074c24689267d434485d04326327bc938c86020603027fc90ba05ac24e491edd0fb48f5345fd919b91c9e86d8072302c3c30c4100508dc85d0432621768176c0c3f0310018841d260c9244ff921740b5805aa24e481c991c9c87d247dba1f811eae8dab06d702fec1b540dc7071301c48939688ba022e0104111e68aa302330b4e82cd22a19b66c26fc142c49a890b749a7074d82d6c0ea885ac02d503a9c1d56bf2a039801d5990c087264727236ac1b5c0dc706f7037d81c640dd606f982c3c6f40920b5bc48294c0a580750431749298499487e85fdb8a982e8255bc20f08bb74393231dc0c20537a13fe485d249ca1480148c112c5b7e0562471c013b509fc836691b3686ce46cf2367d19ae0cda03370337c19c40cee033d034781ade2a5c469901a501aee068e067f8236908d885f204dd01150117c488b0759125ac92e8075464b721a28200a1741092c092f03bc2da783c05255491ca49600ead05d04326230fc0c4006221b60a3d9d1926852803932536c27c5221914a6052c0755a3a890ea0bfe7463d012604940894a77a305d045830162044a08ea25028a3aa91d4e0eb603ab319b918f4156f0393236ac1c4c0bb745cfa2f1c15441b3d45a7a12680bb805c002652173110fc97168f8c07300759491d82e8321810e4c8dab038501c381c640bb74551015890a820566030847bb823721741176ebdba1ff3a5b4013a488ba0479a26f9220488ce83a30fff0759a3ad88226075445fd9238c91ca0e9b0200a17410ea08eab4317044508cdcbf2a1bd021c991c9c852c1248236ac1b5c070a03870387c1c640dd606f981c484082c8ed42ce02c5891e20566247aa20d8157c51be0802856242cd21540a85410050a821add0a85059a83ab323911a2e8cdf033e0236908a83dba13af36d80f8947bf3f2f1b6b245d82fec0ea08ea7074d81d592ade107843932393d1b5606d8072311efc3f2e2490080e8e9f85a91232c13fe485d246512192462426fe4624562471c048c6208a0f9a82d802d887d7c27fc90ba075442d802d881d569589245d875685b10eab846da325d1ffe1b6b11a488cb891343eac5193a19e919ee8cd70337033ec0d080688069381a601b340d5a04dd02c2d0b82489845cd2231c16e60b7212dea2399194484860637232382dc1047c5cd4100111b685c105cd22dcc11ccaa3b0230855507b88081644998e1d9de8c8d283fbc1b3d44c3a33a82c4237686670333c0a400a467e3b046409110a97109f0e32072921b58290044b1276a0d9a4367236792e0c0973466b819b819be1b3d468f034ac0d28068e0a98a86b84ddc19311b548daf46d581b600e42072a29cd08b22dfb075a90c5052e858746a1242da1a2883c253edf5fc4f5832642aac16b6daca8f808a620529814b809b409b72428a2c1882208b5b7d9b040142e831f2d155647db241f120c10a6c0a6e07cba1e610f3cc77c49dd02d480b5407ae42b131a807c54236d0be40bfb07a323ce93f2eb828050b024c83f1493b54337028b819fd065e0ba0864c641212045180c0fd6479b21e81277447c645a9016a9b5dc17410c988c3f031001888176607ee43ce21e890c9093ba23e321c991ece85aa06d581f810dd80df66fef480e08f291f1879d520308f8cdb3e0802846e45a9016a89002847804790103010363fd763fc07408a622100508dcc7f64477023bc1034040e03b52fca87fe847be0802846e43262de2514260f3b4797a3dcd27740f5b463d019290e4c872846d5836c81b5406ec06fb038c81c2437f744f7a4821154408531bf905628200a1741125c092f03c621dd91ddc8bfb09dd11f191de48b5202d504e9413de95f50c950ea723e3a1df96f041dda8f881d522e0821638f4b0b5b1bcb0fb350b08a8520ea51ef20ba08e32038e3812875947b68200a2a78814c949323df47b50fa10eb68f650b5b1bcb11e0526443abc8f5e866a1d6f47ab63d622fec75bd1ea43aa43add1d371e0e16b637961f603044e05242e7d142c09320b830ccb18f36097363b41b3d82dc11dfdec44236d70eab84605158239911564787025b2344d0d148d16468ba335c19b4066e066f8349c0d2c0d3b033e154684ed8277c138e954008d5073003a6477e858340a4850ba691a36c8c978753c7698583b764850b024c8173ea69b0b820858c2e14332c4c2c225cd17744123468d2346d19ae066e033d0336c4308de2e8e191d9e17751d360aec4733235810b0c8d6a8aab23af22d488e9253124d36170410b191aa48e9446c8636d83cc98e708fa6450b024c809d81b2846298ccb112e6b78b6091a19b868dc2d886f40b7a245290281c7fe284014613050f90e428dab0376037ac2f049b964a7c820d835d4259a11b68b9f47afa3cc982f4e0b6159c0b0e216191ad545428aab1fb101c854d36170410b1836ac1bc40deb0719013108e428b627e790fff238ca116011b48cf75ed8219b81ab42c2e173e8f33450b024c82e0c3bd1599622ec912940514119d2e01c133c3cfa08dc85d0432631ac068e246b64555815d88d8e46df60e5853b00c141a6f4390a1c891b560dae06f5838c81ca40e5b06eb01bd08dc246eb429401448144606544479a308c50c22ede080285d060c6a1339184c044404438ac5808209937176f0401635705d0a365b1b288d520eaa464ba3aad08b01b300abf016e011b48b9a433d2335c19f6368f4629032892caa85c2813d46c845a9052a9f8fc564c75542d886db28a57235e2100529d8060a08d62150435ba2a8a833142c310acade891c8c86d80727c67f82bb01d5116b63796153102d6df4ed044d16b70442176e8947454f8150808342b1e1b3486ce46cfa335c0cdc0ce2033d0336db79c16ba1b5c31e81c2492030c950401458790b0c698e3459454f102996f408a86052902828140e041042140214c29541b141ff8aea40184c15b975350e5f074d01d590b54387b0b202eb181ade94d5831f040142e828565832c072146d581c280e1c0e3202b308570176e8a9f02b121605150c04282205062e05050c9682002236d192e889e044f83b4d08d485aa033d2591c67bc302832c4df5d0cfc282c2a663a364a0f3809a261212d017fc0ea6074d03a8c0eb00eae1d5d01d681d2e0e5f8c9d064445dd0c8aa308847940e600eb7475522c3c85862df2088f8d1648aa0075643a8310e1627a269b20ae03a89140c4615230d03a7d1d3c84d8050b0ccb1145c0a2f08fc104fd19ae067a06b781b4011b48b9a5d74822ad568c2c1c474840e209232ea9c872c0d6f435c2335c19b40d9a0677834fc0d51043e42b287214723236ac0db04fc6287c84ac072324518857421788c1cb45924210730075ba3aa98b6e240d1d6305ac0872c45f41a2c875685cfa325d86e20c8b45e502ec90bb845fa0651216e8a844325d197c0c670aaa026ec29b410d208008b9f464ba59017d508d6f435c219b819ae0cda0673819e00d4006ae06b3836381a960d9a034081aa01b440b1222e09173c1914864452772e99917740cab05bb02ec975cab88702090105015962b6e08008b9f464ba31980c68446b065122ec9191685ba060502eec0adc841275cb0b9f464bb13a849dc8c66031a03289176485ba0286116b85cfa325d160c0b0721618b7c868b2075662a801d418af48c6b0633018d08b308cd7035d0366875da0bb24651230280a1815f646d12368d19b4066e03650de2d0bbc322e1ffe0ce6033d01a001ade0d7f06c981b4089d4458a42dd031280a18116b814b0400464bb14e91944aad1051f8366d17348cda0863a342808c20488446ba1084104c10d211b68b9f47ff914b58a5806444313031288a3c8a3f22a9a335c19cc067a0340035bc1afe44ea05f92ab440bc80bcb05cd3157411cc90c7433f2198119b41b520800846102d22235d1ace88260337010d11a16042109110b9f435d0efde26a4141046442159061ba43551c648e364b4f036ac1b640ddb06f9038fc4292b79f437c0875874ce0a2204df02b1d0b30274e173e8c97628f114b518cc06340651236690d9c8cd703370364c1aeec5fa19148d9343652365d0d988cd7066d0337c19c40d5b0340819d019f40b12227524ee820022e7d192ec505467da19f919fc8cff466b833680cdc0ce20673019e80d0006a206b301ab81b3e44ea05890328955a20c66226e85a182002236d173e8c976272832891b348d9b43672335c19b4066e0673019e80d0006a206b301ab8162444ea04732ab4408c224da42d122f28108e2a6a080088ab046ba5bf4084410d208008b9f46330170889b88cd7035091351108f130e080088db433d01a0089a488260b7e8616446bc356c162440f2080088db4673019e80d380d6f06c9810d117348644421102dd811ae88e64271153a85e58a9a8d8683a8c1d4c0e9a075701d600e9c8e5f074b81005173e8c97432621cc01d6e91e503ad03aa988b4885e217f2492d160c0cd6466da19c119ae066e06710344c1b160d93036801b381af423500645a322918c6437103a83119488d6075645af02a7828ac90194719238cd0e348e3746d5836b80db006da06df0379c1c1c072c06fb838781c4e06f2070b01ca81b660ac642b302a1887a084104651832a81444062c46512178018ce096e4751225280a0408cf04f9a2d39165d08b6173e8c974633018d019448c4717650b9f464ba1488362889b2074fa3098889807564633018d0a8350f4586d60b06058381d4188609b1444d903a7d184c444c03ab310e1886e8d4216bc0a9e21d98d340858634c70a2b250f90e4287224a48256701b560dae0609837ac1bdc0e32037a037cdfffd04d50d748d7746bd2335c0cdc0ce2033d43d382003078008d888da61ec81d5916bc0a9e2209217c820328e33438d236b80db00e1e070b01ca80acc43d046551101119ae0cd6067d835ac8804840204258a9744b941005858634c70a2b30299150c14904208232a8084043ee22012335919ae0d1306c9bb4882002236d54b88816466b822a8082c0cfb0473225cd1214068a468b24ed519b4066e034d035c8143c898b3ec3235045f381ae91aec8d7746bd2335c19b4066e0671034cc0d380d6f06c58364c0d6c0d92067f019c074cc8c636b0b419f51a8235dd1af4866e0671033f80ce1063e23cb0f360c9886544d69145c8d668ea28754e0730075ba1d681d54c36b11a80d24985e007504587904d482da87564d8a226c816bc0a1f074fa3098876643a04529014aa1ca4406517ee0e324719a1c69289e98ef4bf8036ac1b5c06d8044d0304c1c1c06e1070f01cb81c2c072a817121594a2b30b0c0e4297f042b1236ac150c0deb0c9b9102833d2ece067bd0e2908b808ba158b0e9a40a64944f0703a40642fde40761d5c11e5020023add0e9cc36f442f8218c1cbe0e9703ad0205919ac8cdb43382335c0cdc0ce206c981b381af423500645a322986d48b9f59710c97874b8397c0eb4436a534dc18e83a830bf50be410194719238cd0e348e36616fa36ac1b5c06d806d9012600dd40df20380838381c4607210396038781b940e16039501be01c44053242b3047940800846e464ba1931860e8b06075ba1d398646885f04318397c1d2e075a040b2335919b68cd703370364c0d9c0c8b46452311818c609d35bf7826f90ca884ec027a027a80a340caa0479a32890b7c3a9146330dfa818267b9a1d2e0e5f0200a11b90eb443132186a10682204842802c0a1601184e1ad2424703179cbac2a780abc0b1603ab21669627aaaa2158cc247054301d59128cc300833f074e617f02c3c1cbe3a8a04b9a6c51136441a21d3f42ee0801040142e830b65161e0550054f8d31c08208a86216182b29083442df176f040061742217c10c60e5f074b81d68758e3aaa1d2e0e5f0d668ea9c7e280eb751a8104d4153c1d5a1c64871a471b236ac0db00db284db42c10587883540ac88c3747072383d1b560dae06d50387c1c640e5206eb037cc0e240720213182c58202e3a6708f2059a8707251488a6c10050ba0885e214d848401d2e42ac458310a64229a0562454302edd220486100214030d90e428dab038501c38a24c397c754e17aa1f8a02c3c85322251436c036bc232285c01d3d2f6a01ae4866e03ab233de0c7c2c3c850c864c471921c691c6c8dab036c036c80dd40df2038081c840e5406f80299230d9186ec268433205395edd509fd0e028e0746d5836c81ca40e472d43040142e8289450db00def037d01c201c760562454302edd220488530a482184018bc2a5617c714ec0ac50df2038081ca80df0053243262275d09d08c5e0d8709be8326283540ac88c36461ba38391c1e87084a76036ac1b5c06d80719039481bac0df3038901c801c0c101708bf014c974ce066404eba19510cb437ea128d169603262515920328e324719a1c691b560dae036c036f81bce0701070701cb01c3c06f2070b01ca80a648ac642a082a180acc422d4332145c83262195174ec0c5e04c507a6128c6124848eb888b852b10754840b087e1ffe05011fb5420e434505d045fd0bb7864ba2e792174173a185e0c2a030b02fdcbc7440191ca4872a46d581b601bb6071a45db1006472921ca91b5606d8070701c6820320b0f22bb040142e828689200c8e524729a1ca91cac8dab06d701b601b640df20707037dc1c3c0e2706f781c681c2e101920f0a1504150c056002b302edd08208852021410744137c09d342cb02d3917b61606161e158a0cf4867c467d26b8d19ae0cdf067101ae81a2e06cc11a8413686d7a1b600e54100643450c7f55cd064c4665033185a7caff01e54cd621b8e8dca46e5a36ac0db006da039081c68dcd41001173e85200523044b1276a13f906cd21b391b3c8cd703370337c0d0c0d4606bb8a97c6efa234d04b9a25c954e48b9720d4220bc0938247b156d040045cfa2059127c884e02f08ab68326230980a38ac2e826ab13d20b401ae919168cd70689c16d9c01041094cc88e6872921ca91b5606d8039081c686ff085660b54e35246a105a20e42872246d5836b81bc40dd604c504f9d13368887128f08db46c9a1b3119ae0ce2066b033ec19f4416f08d90a160b85024c866588bb2425b228ac13b6384605dd09398473411806d36239a173e897344b921780671b034a173e8c974b7689a6c19148c8b43130312817648bd3031905b1065142e7d18d638bb4463819110cf48626066b82ec91ab606b205e582c4886542e7d189c045803222236918d40c6b033d233d936908cd7066d02eec1ab606b00d328b2a846da325d19f60d2706cd02399137640a7194509b3672d40d212e50b9f464bac4f419168c8a431a0319817648c470651236690d9c8d9f466b819b819c4067a066db8d585cfa17784674b884096d08db5193a2e180cf48cf6466b8336819f60681047321159c4142d7c7cdc2c1882208aab7dbd0b0f0ea93aad4abf0dd8811b4bb330282011501d3c8a1f049f903d8223e04c246eda1bb91b560dae06f70394881da8df30803013a1137c84ac74ab040046d7a36cd34fa86d8036d018100e540e3781cb040046d5038c81ca4111f1176a69d90c08152d441514bb9b670754835d235dd19ae066e06b7833f80d9c8f22173ea40d1d6309094173c85ce4b3ca335c1a8c907a173e8c8b5c418c8a85cfa29e817742c9a2d5c6eee080088db45cfa325d1ffe0ca246330191118960bf2454b017900b488af34d8e2109009080a2f1125095f215d0401432629e2135a406544d7fa51710acc8adf030502b190850089b428e0ccd93ee28c7e3f0b0c4a49cd0b5e23250bf21917058457f90461102122e180cf490b50b4508db45cfa325d11bc045605b98f6a511b48b9a433d233d919ee8b8b465f8335c19b4066e064d0356c0d8c0d3b08b28293d80e28a1705df8c5685cfa325d19ac8cdb43382335c0cdc0ce206c981b381af423500645a32291896062462450c4b176504564d250b8b1735045605b98236949b22c9e1d340ea6075ba19a0804a20d5075181d601d2e075a074f292410e9cc05e0925c01a866b219b119b68670466b833680cdc0ce2034e035bc1b2606d0035b033f80d9c0d7a11a80322d19148c46202322b3867520576678108db42372325d0c988eaa5d6322c1c23debb4307072383d19448dab06d7032e83fa08dc70719039481bac0df3038901951142c0a1a08ed219680ea088e65bf50241c128c16d011e7085e0751c02082a082a787e5e158a0eb00e9703ad03a794920874e59cc219b819fc0d3b06b7035c80d9c401102bb3375864ba2b384820b66545838ed9d19ae0cd6035d08d4076d08c47065129a2d145e7d860802841042522d3c8200a1931143e3802020822a8c295a8a52028e3a6b826e0282d276414b87fd210da7fc810061d3e8e9e43ac03a8927741d42372e8c3643093db986dd2fcc836f455bc20f0862e78f50564456522a8c8accfefd7f848a9e1fe2a15040a843fd65feb8fed10b583b4a0b5839fe080285d05150a8e1528ac872147232282c1b5606d8071901c701b760bb743080412110a610da7e5085624297237b88da8fedd0b541d0228b69210470721c2146f68dab036c0294df95cfed07e488a0b7e9d09af0529814b00a5c04dc026d026dc7eec09231fd42fc987e54fc7e7ee08e32438d236ac0db00726039601ca80c948c965fbc8fe307e3e957c48f7a533418f4085e0aa8853481d463f9142d60fb382d603cf91e6687b049dd0f4f8326246b17dd037f10317021780ca89551063b053487f000ea37eff05aa0fbd05aa03c921e691e7e8f6249dd07a88a60a16a87dd03eea1b548db3488a036ac0db4109c7e3f040142e8248217ec6854102a102af87e3e841045dba214c0c200c772ab1155d0ba10b521fa7145b8200a11b90ba08542022f01041176e861005f1a10b010ae058142b802b7c15bc065c048309b10479c100546f622a14390a39191b5606d8071901c701b763f3f440d01038236a843622ef229f5f9d8fc7d0a82557e080285d0454f015890a8410fa45dba214c0c2041221b560db2071911ea870721c211b5606d8071911e88707251488d342a780ac48e0e4a2911ec9150a8dec28b6a3850ff0816b00b543ebe4350233445d10a9f0b030dab036c038c81c8c48261bb6bc7e1bbd079647eda1400d20417410a82112d158f0b626f410c374a240aea91bb0fbe446f622a14390a1c891c8ca32206d5836b80db00e3206eb037780984912e025221508563c69bd0e428e4646d581b601c640dde35b50b0e59133e9c526381ae9102ca3f2066b8344c1a7c0d6f480f064c4719238cd0e348dab06d701b600e58072e039538089f6ca1a2826127fa8260c33ec1b348f227d9a3ed0477b83c3c1e2cfb0209fc04fc07a9a44903d941d481d6c0eb27d7b09af026e03ab81d4c0e9a03ac03a8c49901d3a0ea4fb020cd005011f530f745f5dc3a6df5ec193116be41821d5c0eaf7d470b9f464ba140466086a5e08008b9f5f528faa11574855c433702a4815260cdb06bba3a685cf2173916e40b7355a30cfe06b924af8280be9f86a32e1e46a3c3a980e98fa7619b69009497d06680d66b11f8751be94820022e7d1574855c453b829d8102c854a17653e8b4333019a8757407580d6683a687d08fa0608b0f6c67cca0e9a03ac0fa0d757415ba0d668c47c75bcfa0509fcf9fe1d6eb33105cfa325d2b740eb7428083a680eb03aa70bd50322d7ba68c8a4cca22c5c19ee867c43370337c1ae406a405cf2173915748656032f02efcfcf419047aee0ea71f3001cc1e49c1931172605fe050581d600e603dd4456703a687ba684fe027e01d411d44be22451b0f8c87c70895e1f1d019511ca48e5346d5836b81bb60e2b0393037dc12fe84c15892a1929139e04a105b1a27c9119ee96618b60c127c67064c54f787f540ca88c5b1f1506488326218f053de1fd5032a2316c7c503def43932f898727438ad0e2c8dab06d70371c1cb4cbd20ba0be0f47292394d0e548dab06d701b601bb6072606fb836bc0e341124490c81741624abdf109d3897f8200a193117263de846d58376c1c5607261ef78c4950c948c5b05b1a19517bec895e04bfa130509423df15d2ca1bf108540db2038f3d8482e822edd1c668dae039737f984e7812e84f7c193117260c76063d0195116c60c5b192d0df60719090280ba08b93089eaf5e41c8c86d807170393c436a8b63463d01921176e8bc704af04fcd139eb52a7ba00eab474d0f6c1ee0c2e7d14940eaa4755a3a6814e4240d0dcca90952134055a5ec10d6f846da33ec205c4ff62afc1589046d24268173c88af059124ed999184018326238c90e348dab036c01c840e541023186f08da433d233dd19ae066e06cd035c8225869367b426c7a19f68cff466b833881ade0d9f089605ce846da19e919ec8cd7066d033ec1ab606b0047322c4d26c411b9123609160b5108db422c023690cf48cf6466b8336819f60d5b035802399162640ce173c97aa6ec504fe027e0f479180031dd892c335c17960d5b05d9217701774162d5275a2a38d32c376d22a8377a162e07301e458f24d09680a0b03ac03a681d4e05d05e6d8f521149404fe027e01d411d44862e1d21212b812bc04ac1eab0f155159c3d5b5c778f0303ab49028620ebc8014f7a31d83244287c127e392b02612e965117409d746f921be91b5606d806f1037a81314dea27a2abd4403ab2e381d2c4167016be106d0d31048386fc637ff083c21c991c9c8e4f4394250791b560dae036c036c81bc40deb06f7038981ca40e5b06f981c481cb40e0606ef8e2c813143d1907552eb18797c912c5b7e036690ea08cd703170287c0cf41ae679c33cf203a82dbf02f54f29a79ec8cce066781480148c38e01b7e0f1e10eac875045af86988241c10785bf181c991c9c8e4f4394236ac1b5c06d806d9037b81c4c0e52072d837cc1cb40e0606efbcf29d2c0f1510eac8b0e49d904014237219310c5c22ed5969019510c743cdd1e70a22e808b804104479a10a810a40b8f169f09d744e9a7fa8746026fa14b40528700d0526052385ea80eb03a5803ab22d7c20da1a621bd02df8c6ffe10784393239390e508dab06d7036c81bc40deb0713039481be60712072d0377c797c0b0e78a9141e5c5902628794c0eaa5e58235c96ec4066e03a8233dc0c5c0a1f049faaaa832622e796d240b6f0863a32e80ca88c5a06098144832e410050ba0860a0619250d8792a07505bb102e790b9c8b6f02e0057b80820842a04290411c5a7c287c127e13320e9c89ff128fa14981d343c8743ac06b351a6c17c80bfc074e474d027fc79080758499109b20d8a23a7d30a068e60e4c8e4f46d581b601ca40e46665f0e4e490089d7874f23a681d548b9f464ba1d60194493f91c70090341b348d9b46cf2367d19ae0cda066f8338819dc067a06a30353c1ade234c435b0353819fe046c42bb02b2c77f60400440b29714117e935a0eb43bdb44fb0291c147c052103a93c4c8219010c040b410050ba0bc2b449301258125c0e6603ae03bd81df40784078701df90eec8efe427f013f013fe3bd3058501de11dd6a40d1d63018b80bfc3c1f04bfaf02c1bbe93a506d901ca1892cef8c77d40754474b813f809f809ff03a60397c1d5c0ea703983c1d82002ec3c5cfc1d390bfc0ea6075183aa91d340758074f23a89481a3ac61d1822578781a07565df83c0b82e8269885dbc2e7d2c80964a1212a35bd0d708d72466b833680cdc0d4b06ad81aa015960b121dfb221f80a743aef02ad22f2c5d941001173e8816527022a4c1794444e08008b9f5c77849190f348781761d0b0603aa22c280b080f87039f0aff1996c3a5c0ea8bbdf45850eaa9dee03a8c1cbeeb420e82eb7a1d2e0eae03ac0397c1d548ea31de921d511614eb421d34ef42136612da08008b9f5de4a299c0a6807c245852520874f21d51161437951d2c090342f54378742f903a6c0e60075203a603a9c0e9c875656ff82d7c34c437a4083c243480e4c8e4e4394236ac1b5c0db206f5837b81bec0e0a03890377c76fe0750431708bb5770e8cd7067d83668482086b846b9235cd19b4066e067101a041a3e06c606d1033dc0d3c046c5dc483a7d09b012520f09211801d44a2eb74610c260aef8c32833d035bc11b48b9e422a02dbc166e95ee0a890c9744df828586ec404de05cf217396d2410c74b3ca32fc19ae332c433d0136008d8a184074fa22f81d448a33063d04f88585075492b19f2282002236d0cf40d1306c58364c11b4846c5da422f9c46a08beb06bb235e94d360cda0671034480ce02a360527ada60143608e65514a18b008c008bf020b012d96cca255e173e89734645a1780138c6e1a11b68b9f464ba32680b740a1b08b582e69149e8bb24487baf0866b819b819f60d9a06b9241082002325d248c8d6f435c235c919ae0cda0337033cc19f606a106ab0366819de0d3f035401b1819ee16e6046d2e35075c2152d4201021f8105c1a610d35015b90b740ca25d33218c819760a9b15e7124646b7a1ae11ae4a425466b833680cdc0d9a068f81b181b443afd45d1018180bbc11135d7984ca85cfa2ec918ae0bca02f20ebd90b74cfb2192e8ca245c39b1c82a4021f840b45da85d9418d05c5c29cc0c0c15b20c4c0c4a675b0d9a06b937da82dd3ae785c3866086070312832c41001102c952d021108d7830303038675ae99a08008ed6078303e2c473487ce46b7a10c808604f66757e8ea3074b8397c1d5c0ea6020023a680eb0075a03aa23aa908640430040b2335919b68cd70337035bc19fc06ce48210ea31d4d8ea7075723ab442808eb7876d83b8c1dce8ece5d490ecb8add0ea9c1d6e9a4003ac0e95c3aa451486edc35bd1ae48cd70337033ec19ee81461b268d9643662335c0cdc0ce2067d835c819f43a794879ba7a87c5ba6183a23a988bc1242a46194236d08e40e8f03a521cf11cf686682d130a2623af0e53472b236b81b6406f606f314c582002236d1a268d16468ba335c0cdc0cdf067d835c80cf8239a1d3cae9e911b4889e21e715ba0b9d15ba173d071a536313ef8326238c90e348e3646d581b601b640df206e501ca80df00654462f37ec822602269a2dc317860b42e7d191486444d2002ee831643b581e0c07e207e503f39473487ce4b790fa78d2c84019c3db9018b448eaa84ab09a682e8219311bb68dde46d581b601bd60e32038e03918176e901746110e2e518648c13057b819510c7c2f8e747e39981d0c3a3d89e8a2d481d5ce8c20cf48cf7466b819b81b340d726fb70b620a998445043a285881be037ae872f83a981d340e9703ac01d68743a8e52439524f453fac0dab036c02d7c0ea88726038d01d5971e4e8727330e8460ea0b8e01c3d813f9c80c2d48192c872846d90377c09829533715305d05d04013051bb68ddf46d5836c81c64072871e115331d02236ac1d46e7720802846e42e8219311b540dc706f7037d81c64071c05dba18f0624a8e4e4394236b81b640dbf06e7039681bbe097f420d010410854085205f1a634d13e48c1f0294014a80a3404de44e7019516fe208f3449f816f88e9c10050ba08c97432621ba81bb60704071181c840e4c072c04bfa1921192c841a0631818f018ec0c7a05a902edd0ca88e33438d238d91c6e8caa06d701b601b6406da06fb837280df00e2206d982c58082088521cbe2cb480a88399c059b22dbc0cb40c32460b83a981cbe0e9a03aa21d591d2e0758075701d6871c00b9e5c3d835bd72028cd7051f2cc682372273808b81a9e13dd04014326218b818b40654463b028d82e128dab06dd0376c0982897f4a998106810dc840142e8210a810a409f346fba1bf11b5c0db2071981c78286c40da08dc84de0252227b918260512028d0530832e4100108028b9f42e82325d0c98b935442f010c808600816466b2336d0ce08cd70337033881ade0d7b067f01b381af4112c1b6d885086f40a4ae458501560156616a14391239191b5c06d806eb038681bbc0e4f0260a130922e822ed024c02edd09488bc702f8020f808380bb25892a311818b40b2f05e3219510c080cba05758328918163cca1c8c5a860ba0b8e01c8d8e1ec7202b8bb1c79a18b81d4493a7723d040146eda1bb91bbe8dab06d7036c81b540df30394010410c9088ba2a1f39171c81252f4260c2c18161405841699332d9c3d8e2ec7202b8f3431703a89080285d05c8121c990e508dab06d9036a80e380ddf04bfa106808208bb742151b109c7805d0820025ea83322046c446d2e351118c0cfb440b2335c105c0d6f02ad22cfc2e7413f83a8417410c5c12190c910b9f42e082a380b9c8d6f46b92335c0cdc0d5b03590351c22268b12127222f282ae41480148c0a4a0293044b127f20d9a46cfa335c19c4067a067f811b170fe236a08008cce02900291814940526089624fe41b348d9b466b833680cf40d6f068508ba9218e846109272235d111e0826102d0a2a27f304fc0463846c9c5a830980ba094e3135d064c428e03098a7343098080285d04619255a0176e841044ad810684bfc2d6c3aa45078192c864a463b818e820f084014326238c91c66871a471b289c91b560dae036c036c81bb60721071381ca81c4404c24260a19510b14100e4659010b0210030ca087c52f218140c4f0cb106342d4125b603160c8784cf098782f02ae9843f8286823f42ef927ec100111b6a0420fd688e6833d233dd19ae066e067da4b68a61895782002dff1276a13f91c302335c0cf40d2b034e0e135149e88ae0896220591b36894f066d012d92be88d320270234a820021a601b34112c19962293d1a748d3b466d019b80d2c0cf71c26a22b811a4081644a7812d909c0278a0800846a423102059126c04b644ef09c7820022e7d19f6867e467f2335c19b4066e033d0344c1a560d32066d81a50705a95370d9ea6c490bcc0bca049b0205908c4046a427009e685cfa25cd12e4a168449bb7f6846da325d1454094b09dd0dff112e48a1702860344d19ae0cfb068d01a480d300d9a0473226181944846004d1232ec4f3c2edd173e8bc7063b81840154c1b3d45f1a17788ea4491083c4dfc5bfd430984d541931144410256fd10c7613df0401420d020c826741bd11b5c0e4e20f113b509fca168832a218e999b443602e8431e99afc19c109500ce206bd0bb2841b041085bd03168ed9411b914740a362a29046e429415168a68022e859bc11b90c988532428802888b7d436a921a80dab09060faf82e82538c260c19290be02ede22580c9745cf25a282e74397c08008b0f075181d601d5c075a075303a680ea88b5b0218010c8102c8cd6466da335c0cdc0d6f067f01b39b6dc1e3910ce1eda0802b7ab46d5838c827968e4e4394236b81b64071203900377c098490be02082305910760a8620e1105d090b0de7461941c986f3e8c5a192d04014419173486e901c0488e41c856f02391a15948a8668bf0eaf6f3d0e3f182d075240fb05d04822a2edd0e508bde06d90377c260c2d6c173e8b0a19f6a90340a4c234d0bdb0909417648a7334a50694069713dc84df83abdbbbc909446988b9e42e72335cb3cc2d6d35bc36ac0db00e3207279078820022e7d469a15c504b9a71944b94db6421a8074c1bb00dd99096809fb07518397c1d2e0758075701d680ea89b14049182d6db8c41d3909b881f6248ca3a406b7acca06b94248c09fc373303ad0397c6eae074e4398013710d3412d01d4607580d8a0dd401d2e0eae6e3105aa075701cc01d3c87565b4aa100514a604da124824ee81d448c7a032521c990e508dab06d901bb01c641709436f03848240088530b89a10d915440a860ac5085e10e8a26bc09b824905b67a3a8c1cbe0e9703a721d601d5c075a075303a68142c37184925a4fe5241085aa0515038c90eac8ea246d5831e8865c236d6de4885e1b7ea87454920b6cf475303a68142c09320925a4fe519ac8cdb466f228a8145c0cd703370337c1a560cfe069502399137608ab138f08670ea905200523044b127f20d9a46cfa335c19c4067a067f96e6874d01001173eb69552482db3d1d4c0a16049905c284d36170410b1812d912e68bb2425302ee84674899e09e0a4fe4115c205a160c2410481509b7468b040142e8214d814dc0f4b42b1218b81c249203192d09b71d3d05881d5505d04326230fc0c440f575b60a32596d3c8a1f0727225191b5c375a0ba0864c461f83d5d35ee9202192d05d04326218081f7c87b2430c231e81c8ca4e50c9533ed126421610160caa9e145c0b861b5426a805cd42a2d1b5c382a08008b8605cd21ae119b406b00595a29ec102c8464559f062e064b248082754100111b4970e08d908db433d01a70ba5c89c8242c40a617a42a6a173c85ce42dd1185846dad9b10cf48cf6467ba335c19b4066e03420356c1b340d0e0358036881a7636750d3282c990b28a4d8053d029ec08b008e64d942a99849f4236d192e85c205c30328911cc9166422b02b3c595c236d11b4846c422b10ef8287045990ad411fa080285d05a4922c1816140b071a300d54c6aaa866e067f01a401a6c0d3b0353035b81ae406ce06d182b2c6ab485f211a822f9c17d606ba46bb21af11af49b94066b8336819be0ce20677019e81b2606a206c9034a80ce0064446318d89d0a6c0a6e053783e190f8888db446d211b1117c2a360527a23dc11cca04207c522d78169c9ae70ac50e9b075781d4808008401446da11b91ffe35df440f021dc0878087a074583a391d26040c073d239fd0fe496e6046d211b113740e6e422a0a8d8149e850a047b823995452a0420230012104cf48416041501d010a980fdf42dd012d91fbc8b5e054f0287912940fe747f323f8d131607f447ff03fa90ffc0feb47fd81fd91ff40fef43fe03fc91fee0ff603fd03fcc1fc487f807f707b31139e1fc20802846e5adf21148114c08a703b323b49080088db4b730236908d88ebf551b0293d11ee08e65514a810808c0041603b521d85096c8b5e054f02d390a04094a0715227c90db437ea11b68c9750d123ad81d6407544755ad4bd6b0a85300529814b00a5c09b7074f2d34c68de875642dd02dd815a60ad2065122399203e0c67048381d411d44b59f4208a5c58200ad65d1b560daa06fb01041119e085313e7046e46df01b98088c358d46d7a1b601b9408f3422e15eb8200a1041119e0853046d227cd08a81a571bef0401446dad31c2dcc08da42362814508a82a360527a142811ee08e65514a810808c00411133d21d5918e4841042dd02a7819740428042982879131605d05aaea394d0e548e5646d701b601b640e1e038d0385c0acc51b60c988654462f1ecc8645acf944ac6097359ed897286bb83659a4841001192e8fff02dc0a96946a08be705f581ae91aec8d77435e235e937280cd7066d019b819be0ce2034301a701abe0d6f06c981b401a4c0d8a06c9033f81a3606ce06af019c0173486445a37b46a846dad41d0a60052c04db81d511d3cb3984337033f81ae406ce06d18d1bd16ec05b808fc023991d56b4d30fb0a1d5946a08b5e035d247bd19ae0e0e4707a19e84b9e88da46d5836b80822045406e3836fc1b9c04462bd707545a62a10446a0434d81d570400464ba3ffc0b701e8351a822f9c17d606ba46bb235dd1af49b94066b833680cdc0ce2034301a701abe0d6f06c981b401a4c06b606c5033f81a3606ce033802e690c88b46f040b21978130c04a60307012d913469bde459db353858b8d1640eacb4d344c5b48f846da325d697a3a7a1b8e8dca46e5a36ac0db006da039081c681cae5a861b5e959421bd08db464bad2b01d56b45903ab2d23d131633984337033f81ae406ce06d18d1bd0b740b7608fc0328911cc8c660fb0a191146a096f01b2704004200a16e03d06a350435d235dd0d788d7a466b819b819be0ce206af835bc1b2606d00367035780ce006445a378cfa81d3c88165a389f648b580588446a0322e1ffe313d0645a191146a08be7063301ae91aec8d7746bd2335c19b4066e0671019e81ade0676069301ad81b140cfe068d819c011b4846c502101838130c2a3646c70daf4aca1693864bad01867d80b9a5a17064484c30197867d4060e040b290c8094c0c72425b22cecdef4218da2c410050ac891b342a810028200a41a823742d78a2b41001173e8c975a1688d4019168d934365236591b2e96b0466b833680cdc0cdf066b033ec0d080d1a03490349c1ab606b20362036681a1c069606d1035c81a2e08164423010880842084704b72d02867ea0b9a45d92d00d67d81b153c310400464ba3ffc0d748d7646bba35e92c428cd7066d019b819c40d6f06c981b401a140d2606c5033f81a3606ce03380322d0c88881645f3825ac084404211a0502e69680c065e04c3018384d1c236d0b940b7608fc2aae864ba2e6967d842e6173e8986049f24935554a901a028f02f381376311144e52cd1108b40b12168f0b9f47ff82e88093409860926aaa95145e183a1614910214360c0e0cb105b8053d82c9917348b3b1627040046c9a365d19ae0cdf066b0345c12e68972424e2336820022e7d192e894e025302ec90d748d7746bd2335c0cdc0ce206a78362c1b2606a603380322d15960816449b020bc1056062c42dd032ac56dc2188d4fc325d1ffe0d1e035601ad01ade0d8606c98cd8916160c8b464521978173c865602de27e79181e0932491d0b9f464ba1ae81b34c48a192e8cd6466da335c0cdc069c035a035bc1b2606ce0645a3229188e0c4b0651296d80cbc2e6a1aee23503f15336405cface2c3c9225630dd4025cd17648932035d2335cdc348d4117ce06ba46bb235dd1af49b48066b833680cdc0ce2033d01ad01ade06b6067f01b380ce008da42362c724546c8dfe1ffe092319b20cd9546a086ba46bba335c0cdc067a0356035bc66c48cfe0585843cc5cf4aa4cfcbc2fac3718a8aa1ffe06ac06b796f68200a27bd09f0842c096508f34216091e8d988cfa969903a9d9974236d11b4957649c308db44870b8b846da325d1944865615530b9a864ba364d1b2cb111466b819b81b340d72666f0c9746c9a36596236b111466b819b8145e0a2e06b5836681ae40b8b19698ca2861195cb989e8c4e81916b3301915066866090634662922800c9907301970874e8527a4fe40d388d3b466b819b819f60cf72dcd0be663c3041a128d0b9f464ba2e880c640ca24fcf236690d9c8d9f466b819b819c4067a066d957f85cfa325d30ee8bbf0623832891b348d9b466b833680cf40d4606c9011b1156e85a018e50c9758c125bb417cc0c8a4645acbbc0c640c4a0651236690d9c8cd70337019e819b65b9a08dc8528028d0197116fc23ce173e8c97467da33f919fe8cd70337033881b260d7706cf8322919168c4a6247074c658122a14390a1c891c8c8dab06d701b601c4c0e320729037cc1c5c0e4f659f0b7717350c1255251b4845f51b5782e82193144d2b2c9032a2cb1c5dbc288818b6274e17260c731892a18b816c68aa602e305a882e82193162408604075b03a8c1cbe0e9703ac03ab80eb40ea6075523a681d3cadff060906b48650c8666033401480148c0a4a02930293822588eb749fc836691b3e85fe112c2335c19c422a1433d033fc0e428e4646d581b600dc0070e070f838981c640e52072d838b81c9e0bb7432a231cc624ab2614b73018b83a8417410c98b22f075ba19a80bfc22585150a1c850e448e4646d5836b80db006e006f7037d80e1c0e1f0713038c81ca40e5b0725038b81c9e0bb7432a22f1c18e6312546230248c64c2862e03a8213f992ac10051726058a05b1a4781154c05c60d7fa28e80a3805a8442b089b85cfa13780ea0a86b450b09a6c162e24ec05d921d591274324009f98c8e91d448aae02ab0231c178c846c496606be828a028d80a380ea2474fa1361718c4fcc19968ea242e00231c08d8867a466b8356c0d640b120b45064102808c71114ac0cd2030b0401953de8e524729a3959178e0dab06d7036c81bb606f6071d037981246318203a82c7281d3e84d818f0861dd36ae31fc46c9a1b291b2c86cc466b833680cdc0ce2066b033ec1ad60d6a069d835c819f4046c446d2a8d8149e8a1b050d07860b77c1001173e8c9746452322d18c60c4705df8c79c19448d9a46cda335c19b4067a06a301a8808d88ab74213016802a74319818ce0756475122a9812bc2f8e17d4311f4da401ae91aec8d7746bd2335c19b4066e0671019e80d3806b406b781ad819fc06ce0338011b111b4b1c9151b0a4f84ad951b864ba286c14340ca242de28e082e82325d0c98b17c1150a1c850e448e464723a36ac1b5c06d806d90371c1bc40deb070f838c81ca40e5b0389037781c5c0e0705dba1951178e0cba04918c6080ea0b18a588fa1ae91aec8d7746bd2335c19b4066e0671019e80d380d6f035b033f80d9c06700236223691944aa36050d8293d09b00e9f44ad81470a8dcc60c23c0315503ab2332d627a0c631915316708dd0b9f534d85bb4623e0bb243130c8b8237217c80bf82d3954f7a38c91c66871a471b232e81b560dae036c036c80e020e23071581cb81b940e2218aa21450146c0a3a028e03a8911e68e9f423d0136011b689231585011b108c011fd04732293d27b433ee62a211ba08dcb1380665a17200b8c08f3458b01d5928660b93049182d98627a0c8a4645a18d0188c18774625818981d568750422e0b3383662c49919c433ea118e2b0a08d90400446da318c19148d9343662335c19c40cd6067d833e82114312807512236940ae11b218fc075650211fb98335017f8324418981944863217650eb6620f0b9f45f502f985d94119883d436596222866e0491119385150abf555ea0d964845019b88c9c236d1b268d96466b819b819f60d3b0845106c8b1baafd841f04a48237219315c582e2b16f90bd541d460e5f074b81d601d5c075a075303aa91d340e9e56ff8bf4860e4851402940c23d618688e7186ea1840184630ea0fea865485bf040991c648dab039081cb0186e85f202ff03add0cd009230280ae818200a1931172618ef1645abbd15a720721420d036ac08208de206f5837fc0e1c0718038e010a8098809ab02c12b8d519940b924bc7231fc5f1c100508dcb0b61645abbd10e42841a06d5810411b8e070e021506b5c479c17410c200bb74200a11b91c648e33438d236ac1b5c06d806df01ba80e020704039081cb00db80dca0395030dd2d9c88f344bd850e4612e841c0250820f80ea08a165ea704014208222280948842e4d3f02be8151415d208dc864c57ea238c90e3498ef46d581b60184c0c2306ed81cb01b94072a074fa195112fe84d806550248c0be405fe075ba19a00a022e8145b782df82bca78860c98b033582b8bf511c64871a4c77a36ac0db00c2606118376c0e02072c06e501ca81d3e865444bfa136019540a2602f9017f80a648eb743342e968200a1931602e18ef1645abbd15a72072143912391d08340dab06d7036c80820870e038e039481bac0e0a072d0381c0854143302c12c0e80ca8866205f1978e8237228980a6488ff025222bad23f22a2a0802846e43262bfe9602e2c8b577a21c850e448e47420d036ac1b5c0db202082371c0e1c0e5206eb0381c085408f342c1217200914065442992288825241741184c0610074fa1360176e8e32438d236ac0db006ea038081c840e580dca0395030dd2d9c85f202ff025ec19540eb743340ba580a64850a05110bd643a84100508dc864c57ea238c91c66871a4c77a36ac1b5c06d80613036f81bb60701039081cb00dd00dca039503a7d12fc897f4b67223cd09b005f202ff032a81d6e8668174b014c95b6c0cb702082222810a4be4e5800ad3934ff094a17baa305c184c061006118100508dc864c47518397c1d2e0758075701d681d4c0eaa474d03a791d3e84d817bc0bdf11c648e33438d238d91b560dae036c036c81b7c06e606ed837c80e020721039601ba01bb4070006e501ca80df02f614b67217c80bfc0caa075ba19a05d2c2f92029922898196e08f357cba205d76d410050820888a021606bac5754100508dc851402940be2811e68a3b5753900a8483814681d4489be04b3a27e808402ac4466b8364c1916aafd0623027483a84b0015a720e4648a32f6182e8225d82f1830de31de2c8b569c81c891c8c8dae036c03a8c1cbe0e9703ac03ab80eb40ea6075523a681d3c8dd606ef0bd74080284c244298b96c208412e83fd40750450b010050948841c041f2f5383862b03070d411b90ba0864c4575abce855821ad213c4263bc5de885fc085a28bac17c4095b06d58371c1bfe070e0729016090ca8ae3502e4050cc479c11b90ba0864c521a032dc5e082f15177a21840176e8e324719a1c691c6c8dab06d701b601b64092306ed81c041bee0dca037c013f8215c85324479a13782dda05f202ff0244813dc0eb74751219a157ec11b90ba08976061ba1c851c8e8dab06d90371c0e1c0e320703823cd176e8532430802f88d53411b90ba08514177aa25d8186e872146d58371c0e1c0e320479a2edd091c0610564d2eef0c778b22d5a720e4648a304c1823721741184c0610074fa2edd09b00e32438d236ac0db00ddb06e5042b911e685fe028d03add1d44866804ff2e318200a11b95cb685f202ff017f05a728eb74bc729e211c648e33438d238d90cd00c260655036ac1b5c06d806d903a7d0dcc0ddb038081c301c460e2b039601ba01bb40dca0711013605d2c2ea2428a014a05d4e08f34483814681d44896704fd025f91246083604190788516de53ca0802888605bf02419083c53ca5b6c853244b3a28885ce887504543827f81d568c4e0645a248cb76c11b9123e0a5a02808ba0516de0b7e05bd023cd1d5689070dab855f836601e214c3ba2e69145e0b8b4fdc818d064541971188c0c8b46c9a1b312dda0cd7067101d4119ac0cfb067d047e51284100508dc864c45c9814c9144c0cb706598288811e68aeb457321d41106e0afb04ff02479119c0923058b02d982dda059a0645a3138755c100508dc85d04326230dd0e42872247232391d1b560dae036c036c81b8e0dff0387038c81ca40e1a06ef0381c12fe84c2441b020c829e48bb7430802f8812bc095b02c12b8d4286608f342e4012285aa0195208dc864c46650123851dc248c149e93f9069da47590c24b89519a610064729236ac0e421ad2591704014237217415be42dee461301130113418ef1645a10411d460e5f074b81d601d5c075a075303aa91d342d390390a1c891c8c8e4746d5836b80db00db206e3838681bbc0e070479a22185bfe2df8420d14e48505814101d6e875043340b6f517ccb5ca0802897f42612269c106c143329e50db3486f21b681c6eb4e60802ada51601ab22d58008c3746d58184015fc0e3342f9017f80dd40ddb038081c100e18072c13c4236b81d460e5f074b81d601d5c075a075303aa91d340eb74370819a05b5e2dbd16e40104110ae042812fd0401423721931102e089b448d0244c0a648cb70575220e8573427d80a080a06049181d411d4496ed55fb04014326225f90a648832041b032dca79410055b56841c041f0574968aa129116fc0a260d3f02a28573410050e42872247232391d1b560dae036c036c81d460e5f074b81d601d5c075a075303aa91d3406e00719039481cb60dd606ff038681bbc0e07169c8b5b15b0a041042142d378200a11b90ba0864c440b81070107c04a1044da53c9176e875044738246812260bc716b9014c9196e289e173e89f60505828181d6e89235a83040142372b4f00820889b448d0246c12261026430802e7d0ba0864c45e38b52912bc05f007512332c0ca8ad500261227d814160504075ba248c5a801d420802864c4419020d812ee13d229e50b9f44bfa248c13ec0a0b0282028181d6e8750475129a6c2dda066816048bb28200a215c085013020ba085fc176f05d0425222edd0a0805fc45eb0401423723a9c1d6c0ea303a721d600e60074c075701d681d4c0eaa474d018285912844404438b2601d3ead035686840185a2a2c004390a36ac1b540dc75a0b0401423721c691c6e86d8036d037281b66b4160802846e43952395d0db006da06d78372c0820889711e72cc41601ab22d1b560c1703080308c1bce0701167c2334cd694100508dc8c975600230dd1c66871a471b238dd0be405fe06d701b601b6406da075ba6b490db80df70725837280de406f806d9819a0195405120479a2628082084cc449f825d812f6097a026f01d41287209fe021722a9c0c80075644f903a8955fa8a2a06358364d19ae0d9a081c1b1c8200a11b90ba0872143912391d1b560dae06d9036a81b6e0dc706f101c381c640e52037a0381c082088f344c504018205e040143262b29114b405280289019514d8885c8359d046e42e82133122520bb742aa01609091c048a0246014c9097810ba0802846e46130b22d0e428dab06d50371c1bd604104479a225c12b455a6186685fc2f132c73452b0296c200cac0847292394d0e548e574613036ac1b5c06d8036d063bc1bce06f606d78372c099cac1c089489ae96340b00d5800861a46d581c69184c0de7036c06b490de48d1e080285d0432621c850e448dab06d7036a81b8e0de206f58382c0e1c0e3207290396c1b9c06f40705038681cb42c1516110b0c1184c2c3e0267212802252041045dba6971135c85fc05290147035ac06544575a197135b28b321515046e4326214a01446051204d7223cd0ca8895a04ad89b110b900ccb53b085828200a17410c98898a1550249201334865442500308c0b90041045dba15502c1410055838098a155022669112e537e0802846e422602268082088f342502a8d8200a14a814b4099b426722629094011290613188c86d5836b80e44b00e17d4abf6200cabf4472b226291b64379a1c640e520803017410c348c3745eb8bb7825a0abb9135e0a4b02930291c1364075857e70a5b35050e9b03a903abc1d640401432623ffc36288e9a075703a9c1d6c0ea3072f83a5c0e60074c03ad03a981d548eb3474fa1828184c18ef15b3018690e42872247232391d1b560dae036c036c81b540dc706f1037ac1c16070e07290396c1b9c06f40705038681cb40dfb07038aed50a50052a028e0ac590ca8844405bf06b65486884ce5594865c8200a11b957408a5a0c1c013395750889a0226023cd08208480041f14f282e8226b92f1c8bda0d5926b2c469aa69b0ea104014237217410c98ab8f45118144811e68654444d01720135ca6c442c12332d08580be24ec3040142992ade8135c894a15c32221c082099372f1d04ce558c012601d44ab7b075ba28280ea0a69b0b8208d3425c42fb9593c100508dc85d0432622268089808f3420826bcc088804ce441f02edd0ae8a43402bf019511996863e0639850682002100508dc85d0452b0296c14be0a630803219a81ca48e5343952395d1d6e8dab06d701b600db40bee03730379c0e180721037b037dc1b5e0def06e5830cd565609ae444d0113011e68410422201044099c84980251020f810760bb7426f02bad35060bc702f602dbc1d5689ef0ddda3a891b26ab25066b812e119ac554a0ba08bda2f1d0b32041f0a8a959284b885f10582864ba344d1a2e8cd7066f836681b2e0c8b46452319c18d40ca246239b9482e8212c05dbc11b90c988a37028e023cd1b8e8dcb46d581b680e420e570a72861a864ba19e919f48cd70671036680d980c8b46452319c18d40ca24623987785cfa325d19168c8a43130312818ce0c6a3c9b0b9f467da33f919ae066e06c9835dd576c248d5744322d1914862606350bb285e98bb284ffaaab862d89d284b189f382002325d55a2aadf4651222ccd8c41001192eaabb42e1021ec3630328a17348d6f466b81ae81b341b1c45d9218306514236d555a325e080088db45cd235bd19ae0cd6067d8ab15102c888e11cd2ab011b70ceb03490224c4d341c051c0e8dab06d9039481c8e5b3a11b68c9742e102e1819448d9a46cfa335c19c40680067fa393867d81a100910239a0b840b8621870ea6554f08da422a09d786230c8b83ac2a9584858b8b8200233580d240816425309a3823721c850e448dab06d70371c1bc406f40479a26281446266e1d460e9755231e494ac70a2234fd2a674290029181d5caa321446133a4472075a55050de7437a236ac1b5c0e320391040990c20186a225893b509fc836690d9c8d9e466b819b819be068606a3035dc469a097344b92397c173e9f8a15350a9b01764a682127d04004df10b9f820025789126c6d861d36a98a192eaa3b05c506e20527c3a9c1ffe2a2b1d670d7711a69f8a9304a677833d0344d50b4750137182a530dbb9d5282992274d13d626fa11b68b9f450b07e291264066e04b9a33f81a160d3b06b901b381a26868a49daaa8ec19ae0cda047321ae80d2c0b7305d9297685cd4236d121404860487896f45cd4100111b68c9744850239908f808aa05cd22059197e08c617170e5f544f259e3f7d0cee033d150b846da325d542885b405b503c181f940b9a46b7a35c919ae066e066b01ae819ee0d1611a6825c94a4225ce0ba0864c5301a19a851968a530296014b809b409b7124823ad81d64073003a603abc0ea4075a075523a681d3ca98814d701d4153d88a1a050d8a1d5197428e745b78a7bc3faa0654462d819712f161cb20ba0864c460914fd846da9a9851b08ea2446f0a7951954a76e192ea68b51a6a1ae91aee8cd7033701a700d9c1b15149f05d043262a71c3f14a68b433702ddc1ae40b9a42e006b48176e8e33438d236b80db0072e03950195118ec332e08008c9751a6a1ae91aec8d7746bd2335c19b4066e0671019e80d380d6f035b033f80d9c06700527a28bc19448b7705cd22e2d4cf4452a11b68c9747ff824c8142c13ba146c22378533285f611a6a1ae90d788cd7066f834ac1b0c298446950303d19564f7211b68c974fc527e5d4d16866e0689a1a2927c48690066b83368195604ca469381a5811ec5bba178e0bf603080a5f94364344c1a3c069c025b290e9133c293e08dc864c45c98a3ec525629640479a371d0dc88dca46d5836b80db00e2b039081c980e5c071a030c286d5182411e0032a231cc0c90862e16c7064c44838a51c0c3087214391239191b560dae036c037b81cb60df307278a1840ca88caa062d89a2d0c90a34d431e01ae91d4489be066b8252c13a48d1323ab064c45c9830480ca88cba06398172050ea0ccb53530396d0e5c8e5e4751236ac1b5c06d8071581c980e2007140324219290c5c058a05b1a2a98119c16a211b6846e47292395d1b5606da06f901c840e4c0dcb030c223cd0c0809071483a8d350d748d7746bd2335c0cdc0ce2033d0347819fc06700abb0236911cc8eab422a023dc11ec062e04eba126026547e294d16866e050d8368c4d4c28d8475122ddc0c78065846230648823d0a361143628755473a17280800a8ef42fb08d354b9e84024c931f8a4fcba61dd4cba066e0689a33f819ae982a51c0234d0fc529a2d0cdc0b8a06b90b9a846da1ae91aee8cd70337035bc19fc23f3173508db546908d343f149f9743372690846da1ae91aee8cd7033701a7019fc41b208dc864c45c983ad81d64073003a603abc0ea4075a075523a684d6c286045e382fd80c2022a14390a1c891c8c8e4746d5836b80db00db206e3837880e1c0e52072d81bd01cb40e2e07278381c50dc286c5134aa23c0a64a89a0479a9eb411fc06544d00231cc0c5c9a7e08dc864c45c986ae01226048a032a2160918241a7e05530b638237217410c98a8830479a28e81234048e032a2160918b60bdf0c91064c53d68195119740a36028e03a891d3e898a13532a1d41d3c860a0222099b864ba286c194486ce4fe6219b81aee8d360a502867134f075083262195118c40c730c91046e432621440144408f3432a2172090bc9a3829c426a913f12a10d14b4052813c601741176e8e324719a1c691c6c8dab06d701b601b640721037401cb80e5406f81150a13790be40a1f1371a7f0074f4236d08dc85d0464ba2edd1c648e33438d238d91b560dae036c036c81bce0df2039081cb01c3c072e037901ca80df022a144df213790be42806430201828184e0e9e535727e2919740a36063b019b80a648ccb467f0346c0d200d720367017000b900ca245cd223cd14360b7705b9023f84f7888e64755a28b80c5c098704eba1260264410010802846e4bc729e21184c0caa062d869f81d3e898a032e23aad16fc08f34483814684d160532474f2244c0914099b42662221c15c4049802082160112e6842002a302a9c4c4407565197081693d2a14500a50046e42e821931176e8e32438d236ac0db00de7039081cb00de4072a1150a17c84f7808f3448381468146e0a3a075123a7d0ca8a6ae44a5832a8182e097253458344d19ae0d1a0349026184d14325d0c98a7aa074f27e290cdc0d3b03670293d142c0a1b03a8232891974065446090316c16fc19720c14044404cda5e39184c262a0800a753445f011b10cf48cf6433e2335c19b40cdf066b01ae81a7e0d17035208d3412e6897253c8299840938205a173ea37405d929a08b8cc14284f0e860a028906b48bc74100508dc85d0432623a79176e8e324719a1c691b560dae036c01bf80e420706070f01cb80e5422a142f907e290cdc0cfe068d81a401a760a4f53b021440144408f3432a26b48122c048c02c12332d10b40b4b1555046e43a8224c84eb408f34483a731846da11e8144c08e64b67228b80c0854724e10840142372174108a8272903a822edd1c64871a46d581b600dc40de7037f01c840e5422a142f909ce00a6488fe045da9adc106e083b0bc30e9e82372120411e689071398a18280a245b3a0c988e9e4513a328c195426ae461309a2c74fc9c510c140a1f046d219e90cf88cd7066f81ae81a2e234d04b9a12600ba08bb74bc7238c935a48dab062d837c84e943a792fe022a142f9023690cf4867c466b8337c19ac06ba068b9f8782e829b440ea0a6d2074f25e30192ea2a14813217c81c648e33438d27e291b560dae036c019b81be406e8039701ca81a760d72036709b8d14b426bf44e9a309c0c5c0646135723aad19968cba02e010378237219310a64850a028802888149e88f3432a26b480b90091e4665a226818ec0e9f45150ea2830526c78bf808a850be426b7134f25c101d3c897244a70614074fc287d35fc1b600de413120c988dcf0729024790b9019522fe01026430d238c935a48dab062d837c84e9c5c2934f4281c14140ea243a829a790be804a80b82097282e821931176e978e4a78871a8380a36ac1c64409a1454094b0527a4ed412e4869c4b78234d8ae58b6385cfa5c102b8c86ba46bba35e919ae066e0671019e819fc06702dcd0a1a05b9847e867f041ac9dac37290db0071a204d08db464ba7e293f98066e0651233f81a760a2f3c17040045cfa345c0d48097244b9a17a8105e2ade11b6867a06b7a5d382002236d192e868a468b2345d2e080cda03370337c19de0d72033e02e6911b4846c4abb0242c109608c6045b296dc5c5c2e7d12e4897342f0a36882002236d0804049c029e025cd1a26868a468ba988919ae0cda066f833ec0d420ce3033e015394b80185908d90400446da325d4c5685f411a6a1ae91aec8d7746bd2335c19b4066e0671019e81a26069c035a0344819fc0670046d255d8082c047c025b223990b78a5c106578a4f820022e7d30eea61942f50988812e6882f020b236a82002345d0d188cdf0671019f01a9408da44170ab7846da25c92d8817770689a345d2e080cd7066f85ccd19ac067c0236224282ef85da219ac068a468ba336819be0cef033e25c5820022e7d192ea5dc424a03c480808080e05d3817582a028f174689a1a291a2c8d17434622fb83d060cd7066d019b819be0ce20350836681a7e0d7206cb835280a800c8b464522add0a9c8c66059f032890cac2e6a4a6625b01d6f0c97450b81168149e84e6465f8314888642e6911b4846c445510ef835d235dd1af48cd703370338819dc067a067f019c011b688da4b73055d8d1d428aceef4236d08f808fa083108db464ba172816e60b720a1e88e6865f9753846da325d194485bc465f023ec527c1001173e8bee0f418960d4b0c259e04b9a25c90bc0049c0645a364d1b2e8cd7066f833580d486f8211b68c974689a1a291a2c8d17466b833680cdc0cdf06cd035a81a760d7206cb8322d19148c47065121978197c0b9a4527a23ec2de42e7d0bc20bbf37150b9f4f248958c12e4a56b12bca25484a488bb24b780d3e820022e7d4a9c0816466b219c119ae0ce2069f0364c1af40540064526d805d942e7d1a8c86a4466b8337c0d740d970da60bb2846da325d1a268d16468ba6e5119ae066e066f86e911ad60d3b06cb8326819169fac065701958149e8b9a44878b8b85cfa951812e68d174dca2337c17a60d971915040045cfa24d8105e0ab742f502ec90d748d76466b833681b160d9303510322d1914854e431622cf8fdec2e7d0ba40baa07eda6e5017dc1a4044b9a25c91b2686cc466b8338819ac0cfa4a430400420102138b7048d7c20045ecc2ad4100111b6a503440981028113c0edb0771a5138dcca16e014e410350d710b9f44ff823690cf4867c466b8337c0d740d17035208d3412e68972455d215710bc291ee1d4c24ef478303c2c1e2409ff49f70c9746558c568a872344d1a2c8d17466b819b819be0cfb06cd035c80cf8112c2f07075a49ab24e911b71a550ab50b5f47131b99483f243b867d81ac849b4239a1156938a0db0393e151c05c10b4321ef11b5047c0b790400466b01ac8102c88c605498b478230a033883e0cf685b9811582ca42e2c2e641d6048989322149405200523044b1276a0d9a43672335c0cdc0d4606bba48084ffa4ac82002100814ee0aba42ad217d0469a854e4afb8d76866b2336d19ae066e06b781b38173ca4090b9d0d9a06b924ae835d235dd19ae066e06b781b38173ca4a40b9d245a12458927d48ea8cd706898351848f4920211b68c9742e102e1887544330c69c100147e40816524ba8d350d748d77466ba481921ca19b80d9c112c05cf217392210923e09b43a7e4908100211b688fa047d84ca866b219c119ae0ce20689835181af492020ab8884e11ad89728337247785cfa8d3446aa097242ae217a85d9435dd0cdc0cfe0367044b0bc2c100111b68c97467d81ae81b34234d089602e790b9ca465047322ddc11f60ca2465fa45e82002236d192e88de048785955195e0a4f49da834ed472c25ce08008d6f46b92335c0cdc0cd6035d034581a8e234d055d290e412e6882f102d239211cd235bd1ae48cd703370335819ee0d4702ae22ae913fe61564862a39211cd235bd2de0909614e48d1a126454fa08008d1606a3825c9109c157218240b7e15d70a2a3fcf240d11a68909448568cfb521423f292082906d1b34853a066b8351855d42e7d1ade8d72466b819b819ac0d470bb502ae914e62eca0800a41046cd21b3919ae066e0689834f81a8c0cdb12038816846da325d225858621aee9621433714be85870eaa846da423864bc100111b68b9f464ba2ae90ab8854a0427025c912de8a4a02f081739173c8bb246bba58840cdc05404367108e85c508e6820022e7d19f68cfe466b819b81a260d46066d835dc102ca34d055d215710a94084e4717040051da08e6847a023da11e4233ed47ae33fa08008d9a43672335c0cdc0d46066d835dc102ca34d373723bf11e4236690d9c8cd70337035181aee8f1a225823c3173d234d11e0a14f055d444b021dc173a173ea34d469d0b9f467da33f919ae066e06a3035dc469a0aba4b71014f05d941001173e8d6f46b92335c0cdc0cd6035d0351c469a0aba42ae25b880a900bb2429e0816846da335919b68cd70337035bc19fc0b9e42e722dd88ec4236d192e85b405b505cc8417819b81a8e2aea08fc239a11b68c9742da02da80fc405cc4da4a34d85d9217844b7c7f8444e40c3651a0913d82d808de91ca49fd546d5831dc865c19a046a08a4f49ed06ba8a778e0e82d8089c820f093a3372f0db34805a2fb820022e7d19ac06ba05d9225480bd408164457829dc11b499e4156f040044270212c156e99e408d9040044d1213491096224e08d888da44258105840b4345d0d188cdf0671019f01a94664e173e8d1306a3025cd0bc22aea24722e7e469a2aea2dc42eca46802e7e0cf40d4633272186173f0d6f519f0d7284c5124882dc0b26913907f84186c90174a21942f82fb017d05d94335c0cdc0cd6067ba32785cfa126812e685dc099104a6102d05b845d5233003ee23c5c1fb6561a0b60075a462f08db466b2336d19ae066e033d033f9185c100111b4846c44579149846384f28390a39191b5606d807190377918c435fd0d848cd7066f9b66888fa2ed846da4fe422588d9a46cfa335c19c4067a067f88c211dfe8781446d211b108c2788a080088db446d211b12aec0faf44630118502ac193118b60c8e032a2307c5f1c36a91b5e8dab036c01c840e5444f6428410b446d583948227a8e46436c03778215c9fea098513a70ba10b0702e085cc82002236d4510a2df1169a227811c40edb0771a1ea846da238c0e880e8f073f21d2922588a0a06cd21cd919ae04582e1708db464ba8b2d141e0ef307bb83df843381f0645908f174505a23985cfa8af1174605d403f523ecd140e0a0b050503d8d0f28a2b01ea50b9f514c2281c14160a0a10f728aad0ba40baa07db21e591eac84580b820236942de93d80cf513f90896236691b3e8cd70671019e819fe21840abb0f4f861b27fac61bc10050ba087214723236ac0db00daa451f0fdb09fc844b11b348d9f466b833880cf40cff40bf0e32038402b290ac8854205dba1548208489f80fb887c103a503b9c1e2e0fdb03f51586861b2409061bc877d43d021de112f889c844aa844e073103ae81d8c0ede0773227190e7864c89fc844b11b348d9f466b833880cf40cff44a12258061ba1c851c8c90a806d581b6031de0e520727a1b5821c0398c1cce0e73074503a482b0c39fe20a20c120d690c36888f8893d1c9e86d8072310d58abb0eab864b21929188c0c6310f4a1c851c8c90a80828836ac0db00e520384041e0436a21af111b088ed0e700ef3445b2239072fa22d878583c48276a543a080088db444f0227c08a00760475f213c92814272a11b68c97510ca335919ae067a11102283c1eee0f7e03c721e9143003d6a441a846c4463811801f7e07de0a0407a88200210050ba0978e45ef81589106c041042100205943ee220c07b1a1ee910303d581ea40f4f4896222bceefc2e7d192e88ae10c2219e919ec8cd7066d036680d2c09ca4273230f8126c0794225908db464ba283c0f7087a447ad222bc4308954013950f4747b301ec108b01ddf225921d70ba105d046d5236cd1b5606da039081c981c6e1044186d21d14507039c80ec4077a03de01f002b0c3dca208630da080290ae42612128410b610420c98a1c3471921c691b5606d8039081c980e540c36461ba32590c948cb2208d05d050dda393d0e5086d806d9039181c2442b20c94904510dba4f9861b41741436215920ba0864c464b286c032542f7c5dbc316c838c48642e842e7d126413ba0d892261c0bb854fa162e21a04345153310a4a36ac1c6486861ffe3ace234c81061d4c86762a660a0b414f0ea342e10a0b03c722e7d140e0a0a07ad21e9143002184433d233d90cf88cd7066d0337c0d3006ba034b0345c2a62216845d922f280bcc278e080088da4236222b8b86c2e7d19ac866c43382335c19b40ce20689834ac1a640d7a0a9882ec90950097245e509e383ac215687ff885a117de8d7f43612335c19be5bfe0800897244b9a253c126c205a1a3c8d1f466b8336819ac0cfb067b16e682e8250d82086323e186c9ff4186f0cd70d250400446da8531113c089f0771844b11b348cd7033d08d7906922178427a3ade08028ddb07070130515948564442d914e86d5236cd1b5606da071b90b4832622d88424c8742074383b681e0e07e603290835427f20c36461ba84a042588dab1082a12786d5038c8208a919440830a0b09258f2782002236d422a84380439810e81cc40e7207478835422588d9a46cda335c19b40d1e069320748326283e50e740ec703bd01f00194c13f9106a88429141684264210124b1e3d0c36461ba81dc080285d046ed838381c7e04c24260a46b00ac88bde042d8403860b481f5173e8c9745038282c141420e242ec030e818760c3e03cb23d591ecc924b466b219b119ae0cda0695834c809c8896a13c7040045cfa44b127f20d9a466b834ac1b1620d34493824ac174e14301ddf07214a7d20688925874e8200a11b9415088a30453823b811de0e62075d03b9808e80774489624fe416c40d9a46cfa335c19c4067a067f882e9141416e61d7f064c45c987f84186c8c374a17a1c991c9c8dab06d7038c81ca407120717844f4286c0b33432d0b7f83ad209e8ff0830d9285e87264394236ac1b640e32070911b28237244b1276a13f906cd2366d0d9c8d9e46cfa335c19b4066e066f833880cf40d1e069f0353c1a4c0d66035701a381a9c0cff0589081d50870047804790399c1d2c8b62103d07f84186ca078285f0a0a0b730e6e8393236ac1c6440a61cbe818a0c988c36461ba305c0c0804d20fea039ad1cd4861206098567032a41c851c8c8dab036c038c80e10810640a0a054078b8100111b696e60236223690f58850203da2118808c0176b102d0a0b0505054382dcc1d4240648eaf1021a38c91b5607210393030d92b748b620a17a32590ef48066408056ea08c211b222a0100616c41029472327f850db00e4f03252487020f00c6307ada3dcd11940b86168d08db447323abc08dc864c475ba2d883ff08a12050981de8194c2022472321b601c9e806a186c8c37460b81810402e8e3246d581c98192c862e0b730f4a8822a1c991c9c872846d5836b81b640daa06fb01c801bbe0e120ffd03dbd218e2005078f26b6860b417413fe60986080e82edd1e768bdb05ef0268913de094b1eb705d042a09ae98ff0830d9285e95110e4d0c1335a50b9f4ff307e2910fe0acb026522b6d0bbc47d218246b4a080285d04250912684a589a28863821fc160e056e497a1560882884859215063be173e894b09dd012d9137405de04f1a2f285d942d889e8c53f02e84100111b68872021d0993864ba34e80d941e2e149f0b9f46cd21b3919ae066e0689835dc3f14897244b9a39ad129c47d63f14866e1a77049a12e70b9f464ba1958188e6d2e080088db46c9a1b3119ae0ce2066b033ec19f408e6446d211b111544526173e8c974689a345d19ae0cdf035d036681b2e0ca24645a3229188e063417650c9746512366919ae0d8b06c9818b0645c25cd09347e4617348c8a42e00318c665c1001173e897344b9224cc129c04a63ec70cdb068b035dc12e6849a3e4505d0432627dd40ca89b974309038cd0e348c3646d701b6017b40dda037b01bc82efa259a0e5486d8038d04064ace41848372c8dab0390830d920328e33438d236b80db006f6037901310fb14108020846de85d9418484d54236d08e008de0fa8a286c149e8d3a469da33680cdc0cef067b8345812e689330499150b8fa28293d1a748d3b466d019b80d8c0d1606cb025cd191689323e79050a050b07ced19ae0d1306c58364c12e68c8b424d062c864ba33580d080d1a034901ae81b341655065122e690b9c8b6f058307c810d948d9743662336819be0ce206778345c19f409734499950b85cfa6e1c5d941001173e8c9746452322d18c60c66065d8319c0c640c460f4aa25283e12880a05d3018b10d8c8d8f466d0338819ec0cf22a1704004200a2e7d0ba08bb2424d02efc177c097343452336819c60d1f06b5016f115a60b0a04c92261d133e04a6024422059117c0411020c211503dc81ee6424b024bc0ef08ef244eb21408d72c7b4c3db27b52080285d0429b029b814de0f8643e223e29166c8b5e0f5b0e238200a11b9114c0ebf4f67076187591ecc82e8219310c440f5747b3a140835c87a620802846e42e827af10878087a073d239b91cde8740428102a783d308dab0387038c8a36c7a8d3d6a8dab07a523d6d0a047a6227442d3a3d468dab0375037c80e42094603a827a6113ac852e052f814081ebc89be437c236c81c6c101921ab040142e8236a81c64071c020822edd0ea8901902a9018405f1c1ba81be4094613af08db44b921a291a2e8cda066f8347c1ad406c6033e016f10c588ad3056901268132489874baa09a6820022e7d192e8fff0ea226e303a921e5b4493824a80e6404040a872344d0d148d16468ba335c19b4066e066f8366819d40d1f06c3834ec1ae40d9706452322d0c480ca2465f01978149e8b9a450d016e0181e044113250400446da2e7d3c8c840a044f05c2d19ae06ba05d926eb412e48bd30ed88c8a85d9232891aee866e0d9d0b9f46b7a6d786b941001173e8c974ec1a299c0a680a6b073b0203c17561db04312077943c141e214f1682e691ade8d72466b819b81b340d960651232f86454236d192e8cbf0651236691b3e8cd706710357c19fe0b27422b08e6864ba784817349e18064521978194491fd09ed8d9a86c9a365919ae066e0b2aa34ec8fb4236d1ade8d73466b8338819f6069e08fb08e6846da325d11bc1dea0ef62335c0d10069206cd0595419448b9a46b9235cd0cdc0ce2067b834581b2c069e04b9a25c919148a4f465d8319c098c046c44aba1210269435bc230a2e6a11b68c9744878146027862e6a192e8b7302dc02c8c3bba0ca24b860d9a85170957846da325d3b620c8a432f032f819760c670ee9023992e1833ee3ba01dce12e51dcb04b9a345d19be067c11b5170c034401a4812ae9dc20527a34ed0cdc0cf711b508db47ff8131809a484840224011b119ee867c43370337c1ab40d72035201739156e2c2e182419722d2a1b3211b68c9747ff8322d1b2686ca46cb2365d0d988cd7066d019b819be0ce2067d81a200d240d9a0358034ec1ab40d72068b81a9019f40b2644b9a25c9156e0b7305b9016e0347808e64651217390a30046c4527a1180090804c604aba134918362c2e080088db45cfa325d1ffe1d524dd6825c937508bd30254017a0129c09520439010e808e00c8a46c9a1b291b2c86cc466b833680cdc0ce20679834dc1b340da7068f8361c1a760d72067d0756119341d5442dc0303c1326851e0ea98660864ba328914640a1b149f0b9a42e116d185cfa2ec90d748cd7033d0364c19169bbb459188da85cfa2ebc0bb00e8f07719b5f8e30875011d1e0ee3389b0400446da2e7d192e9d1342050227808a008a20403872a91b2686ca46cba335c19b40cdf035d036681b4e0d0e034b034fc0d600d170352025cd12e49cab0595216510bc20b7202dc02ec9127c8ca2453f217a817a605e804e5215710a3c05ca0cc10400446da2e7d192e9ca84409021cc10ec080604058237c08e01caa46c9a1b291b2c8d9743662335c19b4066e066f833880d100d27069b835581ab606ba06cd0369c1a1c0696034d034fc0d600d3b06ad035c81a2e06a4067d025cd12e49cab0e6122dc80b700ca24e64a2e880bd40bd30254017a0127c89bb0e68a1728197e05c202ae0293d22ca0a7e02708b2a87ff817390cc0857a028f02c2d13948b22156f0b9f45d9224dc143c0a4f4517814584abc2e7d17349cba05d921784164c8b1342cf046c85cfa325d174404a804a7024f9395c8cbf02e10293d22ca04e10b290c974651228c89ebc312cab84322d18967016173e9c250e4fa335c1a260d9304b92322917a66f3e192e8cd6067d8356c0d740d9a0e3e8725419169c632d4504004365236591b2e8cda03370337c0d600d72068b82e6912e689724e428205912a46f4208008c97420b020bc164e8b2b4589a189081c4100111b68b9f464ba2dcc16e408e646512146038c686ca46cb2365d19b4066e066f81a681a760d170527a25cd12e48a1e449b824d836c22eca19148632379f0c974789054391a26868a468b2345d19ae0cda03370337c1b34069a069d835c81b2e0c8a4645a1890189c6fa208008b9f4e1286f7117541bad04b9a25c917a6095202f4032291b2686ca46cb2335c19b4066e066b033ec1ab60d9a0358035c8102c84160417870b017348b274595a2c4d0c486c4611b68b7305b9068f011cc910c428c1b1c82002236d173e8c974533829ac0f94080a05d3070151b2686ca46cb2365d19ae0cda03370337c19f60d9a068701ac01a760d1704b9a24f9189c0b2a4593211f009c20b72377b0c9746452322d0c480c4e0df9824f812e68d1343452345919ae0cda0337036680d340d3b06b91be8864ba1a191a1c8d0f466b833680cdc0d9a069d01ae01a6c0ca2465f01978149e8b9a45b98a1e82f081270156e884e102d04004dec88db85cfa6f410ba46d22173485944593220b8127c845a027082399121e293e36aa08db45cfa325d19169bbb462581890189c0b7305d921ae91aee8cd70337034cc0d380cfe0367153d8473254e865142e7d192e8c8a4645a312c0c480bb2435d235dd19ae066e06b781b3821722e6a1a2e9ba4466f818901b2e322e173e89724dc3a2f4cb1cc325d1a268d17466b8337c1b340d970651218c8645415202ae4395c89ec16e016142e7a203244f61bc40deb29db0b9f4689a345d19ae0cdf035d0365c34802eca1896049a0645a6a604b9c286c65146d9020041001173e867a068985b31369e046c446d225cd1764884b020b035e9102c8ce20ce10b9f4da7a335c19ac0cfb0abb219f119f48cdf06710345c0d986d621a268d17466b8337c19ac0cfb033e157684b9a25c912660952102d0bd2156f0baa36910cd7033701ae81a2c0d9605d926d304b94312c19168d9343662335c19c40cd6067d9b1d85cfa364c2d988bd319150b9a45d925bc06b7c2e7d36728cd7033d0364c34800bb246bba35e90cdc0ce236770b9f47ff954a867f019c0abb42e7d19ac0cfb035d055d917648cfa4d2023388366435ad0d6c8cd7066d019e80cd8067e2aed08af28490b9f4d892335c19ac0cfb035d055d91764867c4d4214c3822b08da867d1576864ba36681b4e0660194506ce440b219b866dc28bc65143a7913661d3a1ffe553a0b8444320c20063c17c70a360ca909ff02808f2e846da2e7d12160b8a0236233e919c406cc0d200191119168bca18e50c2302e305828200a2e4c08540aa302d90aca854f05b282e821931187e062213a704014390a1c891b560dae06d501bd0317a104215f6247a153e158a176e85ee0ac513a21c1d045411b50df24a6d89f2833d219f119ae0cdf035d0345ca8f410052358842a0ac5111f22e90444120d0a9e158f048e0b05064c422202df8354a19520ba0864c461181840a7ec21682c141ae92f5035de080285d0461921c850e448dab06d7036a81bc40deb071901bd0133684ce44c521288135c8bb744b104108237217411226048a02c122f7c665c100508dc8bc70cfa026281336888702220104111e6889702aa012282c1453e0353a8dae06f181bd0bbc44f606b7c219840b41468479c19310e0407220299219906194420468bc5ea833288cf6467ba19f119f48cda03370337c19c406c606b901a900d980b9e455d2322d0cac0bbf0c590cdf1a2f044429e1099b4803241ec6f3c45a44bfc2de88fcc36a91b5e8dab036c0379c2c2806f234e10ddb4377236ac1b5c0de2037a02628266418280b1030de173e8fff05f99a66846da17040b88176b21fb0bc617650b9f464ba1878589c2d7c9224236d11b4846c445501210473411b911e688963497086e487f84108af5a36b8372410012f54185108d90b9e42e7259002cf28cd72c090b9e4d1e05ce8237217411b540dc706f5838c811e6912905dba28dc184426ba173e8c97461d030ec32242dcc16e4595608f822da33e88666033401480148c0526074d81d30173e85d0475383ac81d6c075803ad03add225893f906cd21b391b3e8cd70337033880cf40d1306a3035dc19fe08da4b73055d81764845403a823aad143e062e050506824176e8e3246d5837c813ae8498049f825cc3a74308817ec1a000619230d90c140b060755229cc55d41c850e448e4646d5836b80db00dee06f98393c13a68648431e09be874d83a9c1d640eb603ac01d681d5e074c0c3ba67881d548b0a053985ea81574999443522337c33e4100111b685d043050666519ac866c466da5ea919ae0cda033702c180b08067a06a3035bc1b2606a2067f0236908d88c260c7782edd321687214391236ac1b5c0daa06e3837ac1ca40e5b070d03968200c19b4055ba10980a9c8b3f023082e6908f8239a08028b9f4326214e014ec0bbf0755a322c1d6e99a10c9b81041110e14f245b782de81734865442e012178237219310a500a37028e023cd0ca88b7b20f305d04cba03098161c198b2f1b199102ae2615455d435191a8e8cd70337033ec1ae45e0e161c190b4c87a1c850e448cf7433e233e91b560dae03370337c19c40daa06e3839481cb60e1a06b901a900d9810060c940aba8200a174117260b0602c20309831de0bb74c85a1c850e448e4646d5836b80db00daa06e3837ac0e1c071807290396c0de80e1a06ef04018321e867a467ba19f119f48cd703370337c19c406a106b90345c0d4806cc0c9402add0a8c193f0208210800898193742a721609146e051c02ce0b92820021044110e08164c9a81d41143e04a2099d044c04b109ae8200210050840084e020825790110e074e42fe0256c094004ce452b897f82002100508dc8b9f4326214e00a780a7605df820591d568c8b021003add082088870a7922dbc16f40b7b05cd2195111e685c0051d1217846d211b108a808be31d1040142e8230cd0c348bf605ed0295814b61006475ba39491ca6872a46d5836b80db00de7037b036bc135c844c02082221c099c84a203a8218982dda322e1c64871a46d581b600e42072a0803061a820026284319c0ab744170205908c408c6075121d59146604b0063f8634d1b560721030d2297c200c89f34a6e0e5386f7037d813e684fa428104de86a321a9119ae0cdf067d8365c2dcc0750450f862e10e42872246d5836b81b5406f40c5da1288110e133a0802988a42aa041082e8230cd0c3485ec05fb02f6814ac0a5f080323add1ca48e5343952322d1b560dae036c031181be40df706f78274d13e626fa0800840142e821518084c08164208822b80ea0988a0619a186917b40a5608032394d0e548dae036c01bd81b5e09ae422604108200a1c851c8c8dab036c036a81b6e0de206f5836ec1bbc0410422602588135c842e4529021bd0bf85826080088db45cfa2ec90d748d7646bba35e919ae0cda0337033880cf40d3e06a301a8819fc0670046d211b12aec17854585016102dc80ab74213020590a9c88aa023088e685cfa1f201f2c2eca080088da4236220b8084c205a173e85d405d502eac0bac0bc705d103a5c1d5e074c0c0d2298c305c17b6074d83a9c1d640eb602e823aa90c1417ee458303098bfc4100508dc888702220104111e6844c02450160910b626ba0a400a460293044b12f8093f906cd2367d159c060a066b833880cf40d3e06a3033fc11b495760b7205ff855d45f05159c060a0bffa1480148c0526089624fe41b348d9f466b833880cf40d3e06a3033fc11b495760b7202ae9160c0e9b075383ac81d6c0c262fef17ee458303a6c1d4e0eb2075b03098bc745e3030d45b980ea0979d0bf8030cd0c34866a2e25178c0ba10db21c8f17aa0bd2a335c19f60e9b075383ac81d6c17e146a3a1a910cdc0cdf2f59040045cfa157115748a9202f502f480a940c26058701d59102c882e053b820bc11b48eab433e233e919be0ce2068b81b3009700c8a03a723add2f12866a02ff0282c16be41b62f6e8520052301498225893f906cd2335c1a8c176a1d550eaa458505ea82ed48d4646a3a1a9119ae066e066f833ec1ae4067c2f070cd6466da335c0cdc0cfe2f0b067a069f035181ade08da455d22e7916445b920ba085040bc722edd1c648e33438d236ac1b5c06d8038081bd81b94072a080315c482e825e250e428dab07190bb782e82186929f8401a0c14133a0cf40d6f0b588b9e8200a36a81bc40deb0208213109f2c236d136617530ba488e684c5099b867da33f919ae066e033d034f81a8c16cc466d8236908b008ae2e3308aa11cd040045851633846da325d12e497530345234591a2e88e6466d019b819be069a069d835c80cf80a4f42362287912160caf1735048408d908db44b9234591a2e866e066f834ec0cf80a4f447b88da846da26cc12e4868a468b2345d19b4066e066f835a81a760d72033e0293d08d89576050d8242c0b9c8b9a458505bc820d099782002236d173e96cc466b8335819f60da7040b22399115408da467ba19f12dbe866e066f82f48179e0d72068b82e6912e48b77051f8198088641001102c854a02ae22add161415022da410060ba0860045dba514871f422a808c4205a19ae067a11b517042e0d0dee06fb013784f7c26cc1264530e1a268d17466b8337c19ac0cfb033e16e6850b82dd8087c11fa11e68654431d02e3c665c2c2c2e7419b81ab4057616170d6f4b302335c35d416f05cd426ec4e3c364d0d988cd706710335819f60cfa046d2549023641001105c15020b080a8f0ab90540156f0400467b219f119b40cdf06870345c0d480972425c22add1366082f127d0853096508cb08d90510022e09d7832624018a22c10010cf4068606898236912e484b8420b16b28200236690d9c8d9f466b819b819c4067a03430344c19b60cff046d211b112e484b8420b05490136624fa21e6173a1b26967e1b2d0c9742dc02e791ade8d72466b819b81b340d9606452322d0c64062419451006205305c1054b05a18719238dd1b5606da24b105d0432621808180c30ce17fc515a19c40cfa11b50daa46d7a36cd1b5606d8036d01c840e540e37202f05ba210f0e5f074b81001173e96210b3ba299c0a68055a46a32351d19ae066e06b902e790b9c8b7602dd165585cfa3a682cc00b9e42e7216e016ec05ba0b2aa335c1a8c0d8b06c9858bc17648be6055d215710a740bd20b1f2321913fc18b208008b9f46b7a35c919ae066e066b0351cb1b4325d1ffe0cbb183d08db464ba33ec1b344232192e86ba46bba335c0cdc0d6f03671643864ba35191a8e8cd70337036681ae40b9e42e7216e881c42e792192173a08008b9f42a502f48102c8c8a466b2335c6c9c58bc17648be602ae22ae90a94053a102d0a7305f50aba820022e7d0b700a72084322e7914d40acb46b7a335c6a5c19311964317e11b68c97435d235dd19ae066e06b7833f80d9c0b9e42e722dd80b7442320ba08ddb06f9025fd09d0895b025602edd137c8e3646d906f88200a214c0850097f4a8c89ab8200219e81a8c0d6f023621569248c0b9e42e72109821e6854e433f23368351416e8aacc55546fb43ffc1a260d7f025b225c9126e2fbe08028833041b0b37846da11b916de0b76048302399120e23ce0bec093709710b9f46cd25728367410050c989244083c21c991c9c8dab06d7037881ca40e5b0389055a008208833041b041c00ca8851c031d01718665c335c0cdc0d1306bb82ec90bec54e208dc864c4609819510a38053245118265811e6889a09ad06681d6f15ae061b21c851c8c905146d581b6014a40deb071901c20a56c19310c241020432a238c91c66871a46590304c1b560dae036c01c980dec06f2064b2131014a413520ba08e524395236ac0db00721038d101c86d7a509c80343aad1d460e9a03ac03a980eb405b804ff855f8173c8520052301498225893f906cd2367d19ae0ce2033d033fcabb435bd2af635ca0b583c8e19ae066e066b033ec19ee0400446da236908d88456045795208627093e871921c691b5606d8039301ca8a66c28dc4d7410050c98885302140517d1356851c0a7284c48a9c8b9f82e822c3c225a158a11b68cfb0a8f93fd831406588325241212a9e1c9a1b561c9a111e08bf27fb094f102d09ff027f0f1b86d5871c8689835fc29860bef12e70bb245f7a1ae919ae35fe142e08ab0527a11a9138e84ee13770cf6466d0696850b04c8847323289143c0518149f151814ff093712e709370a98a12d913b626ee14161114223f0b9f449b81391177425ce11b68b9f445b22dd811ec056e453fa2efc1776322e080088db4457022ac102c88bf11cd0b9f4a6a097384c384c884bfa26a9127e13120bc20bbb12e70a33051b823cd137c045c13a70dab071910d5827b04ea820022e7d09285406116c236a106610420cdc365a1894050c0cb10bb24651216e88b5c35cd19c41a7a08008b9f4493812d877541951176e93a60e550dab1b550c2628bf0612028e030c90a648e4746d90e0785870aeb8609142885bd890686d5838c88ab413104d5438391b560e320729040188ab431ec32a430c918261952215c895b176f05d046d9a1b6886bc1280208436ac0e382f8e1b5c37de1b5637da08008827041309cb866b2335c6734335c67dc530c17d62eca0f2c94c929910401420f020f84ebc1931192c864a462d90498a1d8f3783d0a506112963d9a098813520b583aae29802e7e0b7c23ce0b581f6212e685e6096d06ce225912031bbf08b308fd0b9f42e82325d0c988604060981951176e8cba05e383289176485ba029f056e82e8215912036517e08028b0f054f0515928fe8c130a48240190c280e524729a1ca91cac8dab06d701b601b640e0e070f036bc1c2e056242b3020d80b028428082105d04326252180ca88e524395236ac0db00721038d12098611830d90e428dab038501c380acc5172080285d04a36030dd0e428e4646d581b601b54070a0387038c80e10056602b1220d8082084280817858182e8240191ca4872a46d581b600e42071a08178c3383262309c1826145c0ca9040142140214c4d74171857fc47b92420854123250e0e054f0ac688f7a514423de944222ef0dab1c650e0e483d90068719a1c691b5c06d8070f038580acc16061c348dae0e4511d61ae506544611861a883d87268719236ac7074335c1b3444b2184c486a091085181945079644990f56823722448122e14ca0ba0864c462d1012823721200090414ca0c5413920c988c9643252411518b40661038d219510db01caa1d3e84d81d3d0418446d24b30671c1931198e0661169f07264394236ac1b640daa071913fe85cfa325d18740c3b061f01e851ecc8f56479ba28a813ee0a1604f1a13910d308cd71a5708db464ba336d0cdc0cfe03670239919448a17028b13f986ef9174846da33ec0d08124e11cd0cd6466da335c0cdc069c036713af84af018f04f7c38c81bbc45d208028e33471ba36b80db406f606d984f9420841828266445207234100509ac885713550d1343452335c19b40d27034b026ec2724293d19ae1a72102c8cd719ad050c149f0c9643252316818ec1952196e14ca1ca4872a46d581b600e4c071a243905d04325241d91ca48bb746d5817c01bb642ba194490821adf04e64695a1a5919ae0cda06cd034e89d7c252c14540a160499012d91a268d16466b819b81b340d3b08960a4f87ff84ea81e568bfb0f210fff02ff02ffc7d1425785dbc1b6038d43bc918f41e0a2464393e1b56389a080088db45cfa325d19ac06720679833ec0d0806880349035580d740d7e0364036681b4e1346435c235cd19b40ce203408347c0d5006c606d101a7826aa136804732286808fc9370065122e1c145e0c1b03302293d15e689a645e90213813b40bb244ab220590c0c4bd2173e8c0e0265215b90cb089c602f08164862bc1001173e8c9742e2028b8249c935806512286c181c04ca42b7220bc0bc208164213122f85cfa306c2692198211b68b9f464ba16e816ec11f808770328911cc8c1b03302493915e689a642d0125a846da325d248c9337099021704173685ba05bb047e0194488e6460d819811674493a11b68c9742dc02e6d0b880b8704732328923fa0c0e0991a337c1aa6056e458f82c7808fc86584683a33886d3434180da411f008fd0400446da325d25d2919f42e202e1c21dc08e64651247f4181c12f4040b2129816b6124b0980a1aa11aa48d534355233680cdc0cdf0671034e81b1c0d0603690348c92b42e7d0adc8ada495e815e00cb0884f45df8234814fe847e4350219b834141001126604ca46912348d19be0ce2068301aa808fc882e0add0400446da325d25248a2e028f028f814540a2f08fc0239918de0ca245cda30382546056e456d215e015e412ab0965a1008115404140465811f908d48681466d0cf6820022e7d1ffe0816495a04af40cb08bbf05d9229fd17ac8d3f42fd2336836042e7d1b4686d243370337c0d400d22053fa178426542e7d133c04aa04c9a2ec91a448bbf066f81b4832c41001173e8ab20539814e81764881642550bd6820022e7d1aa48d534355219b819be0ce20687834180da40d23023f21961099485e004e31288846da325d24ca08e645bb0286817368b87065123038943c105824f449c808fc86814341234191a0e8cda03370337c19c40d3a06c7034881aa60da60527a13290adc8658427f0178862bc2e7d11a608aa04558293d1a748cda06870347c1b4404ca432c2178024f42e7d192e85c4092722e6d0b740ca2460d81981134c8af34278017a831c4376c1b66449216ec11d2450d0234c23f4236d145c0a3e08e908e682e20488868d01a4890c4100110be0863102d0c130289099b82e721710918c19311c64871a482ea36ac0db00726039501929192c863a20810beb23fd05ce4917a35bd18360cd706ab0af3836c0e4685cf243582e74325d244810bf05cfa489022580b9b46b7a335c1aac06ba243b0b9f46cda1b3919b4066e06ab835dc23402bce0ba092190c950b0f186d063c176f098609a10c73199707214723236ac0db00e520727907682d5016b83f0c371d1b56072620f105d048b9056488178c368531014b80e600eaf03a9120086d907288727236b86f9c46d9238847ce17ce2eca11b68c97450d0286c861c317832e428b8145e431e1434293e09342eca126629fe23d211ee48f611ef82c806588587917582d7016b03ee438491b64072820f111aa23cb0e52072d839188f1416b875bc275d150c251a0ba091d942e82193118240bb7432a217188b441741205e18620b88239a0b7c19720cdc33de093012da129412da088c241a10fe0b9f464ba286816ec0a4f423f228bc11560ca2460701961099485e018af040142372174108a408a702d701dd120f0872646d583898176e8c7705510b4e88da216a83b5416b88d8c2c3c23561742080285aa03f0a16b023523ebe0b1044de225a1592080290d20587845411c1c8e1246d5836c81ca4072820ed0c1a17650b9f464ba2e6d0b740ca2460d828bc134c9022033022f4c31c440a0394434ec527c2a782b1410050ba0914d02b1220d808208bb7421401840186c858248bc0721846da325d12160b8a023623289210419ea0ba0917122bb0e5207231017846da456064bc36ac38742c3c229a0a9e0ac910ae489484c285510bb783842384d0db006da072301bc0858c3028188e1962228c391a18f60c1f1997050e0cb1040045cfa29ac589c1005158e8574442d8107020842d781594840145af114f82a1041085b902dcc861c38390e108dab036c039481c8c44f6159490b805430410838421b601c8c40a608d888c6102d06d80e1104dc0e9d06d81bbd10b446d581c3820528e46436c037780e1044ee186e902d186d05d04857242bc89b42d780a822b2a080290ae4261244b8158e8582441f0215c20841741153e2ede192e8cce06678ca28200a174109400bb744af84108200a42b9098484ae025084108200a21ac10d4104208dc864c45c981420142408ea023b0124829942d8886a42e7d1ffe0d470360815710ab48bbb0bf10b9f464ba17501754328a1a8c86a4466b8337c19f6067c21e704014208210d91b548dab1b7508d6446d213f0465c100508208daa46d5836e80e4210bb086d08db446d211b108f8090b11cd08db464ba1710170e08e645bb8ca286d5236bd1b668dab036c01b680e42072a071b8401886ac36a91b668dab036d01c841c6e40a617ec2ede1c6e2ede170e431e161e40a61b66900b06d5236bd1b5606d8039301ca883b436ac0e4c192a18d62d1e170c05c2046da325d16ec05ba04732328919fe8ce21b3f05ba194505d048572257c5dbc1370814c19580cbc328a0ba0856442a90bb7866b86b282e82376c0e420c36485722f785dbc1370260c32ac30441591186c85ee176f0dab0e4307214723236ac0db00e320727904586d5236cd1b5606da0393038dc822c1c981c6e41e211b68c9746a32351d19ae066e067d836681ae4108a05cf2173916e60b72047322e286514236d0920092211cd0b87194505b805cf22b5920601ae219ae366a19be365e15ec057c0b4d06b0466d06b8866d06b086d58e5285c7091e862d065c82e82411c325417410c988c96432523168207a19520c988c5a032d0b378833064c8527a28b8473423cd08208dca436c0daf8390a39191b5606d807290393c192c864a462d10498326238c90e348dab036c01c840e4c072a0619232590c948c5a208d064c4390a39191b5606d80719039481c9e410a0c74195218ee2f8e18ee2ede0cc219520ba0864a45ed8bb7864b240fc196419520ba0864a46398bb7864ba1ac81b3405a142e10ca288190b9a85f18bb7866d01ac0593c2dcc593c2dc86514335c6b7c3368354418405dbc1120473417410c988c1220250caa0ca91027186d0db21c25061005db85d08611865486118304832a428a81296269a20361742142c0932099505d0461b230885dbc26c88084174117ee2ede0ba0864c461ba30d918260bb7460f865485150252c268410050ba084a0200706da1c6f04ae0821066e19fd0b6707e30193119a40cd30ca90bb74208238dd0db436ce

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19383 23478 == pos 8 ||| neg 12 ||| neg 32 ||| neg 48 ||| pos 72 ||| pos 76 ||| neg 96 ||| neg 103 ||| pos 114 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 12 ||| neg 32 ||| neg 48 ||| pos 72 ||| pos 76 ||| neg 96 ||| neg 103 ||| pos 114) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19383 23478 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 4 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 13 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 57 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), (sz.lift (by decide) (m.bitC 15 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 27 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 1 (by decide)), (sz.holeEC 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 5 (by decide)), ⟨(sz.holeEC 8 (by decide)), (sz.holeEC 10 (by decide))⟩⟩, ⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 14 (by decide)), (sz.scStep1C 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 2 1 (by decide)), ⟨(sz.scPropC 3 1 (by decide)), (sz.scPropC 4 1 (by decide))⟩⟩, ⟨(sz.scPropC 5 1 (by decide)), ⟨(sz.scIncC 5 2 (by decide)), (sz.scPropC 6 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 6 2 (by decide)), ⟨(sz.scPropC 7 1 (by decide)), (sz.scPropC 7 2 (by decide))⟩⟩, ⟨(sz.scIncC 8 2 (by decide)), ⟨(sz.scPropC 8 2 (by decide)), (sz.scPropC 9 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 10 3 (by decide)), ⟨(sz.scIncC 11 4 (by decide)), (sz.scPropC 12 4 (by decide))⟩⟩, ⟨(sz.scPropC 13 4 (by decide)), ⟨(sz.scCapC 14 (by decide)), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 12 ||| neg 32 ||| neg 48 ||| pos 72 ||| pos 76 ||| neg 96 ||| neg 103 ||| pos 114)) (b8 : f 8 = false) (b12 : f 12 = true) (b32 : f 32 = true) (b48 : f 48 = true) (b72 : f 72 = false) (b76 : f 76 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b114 : f 114 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 25, 65, 97, 144, 152, 193, 207, 228] := by
    by_contra hno
    have : (pos 8 ||| neg 12 ||| neg 32 ||| neg 48 ||| pos 72 ||| pos 76 ||| neg 96 ||| neg 103 ||| pos 114).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 228/2=114 by decide, show 228%2=0 by decide] at ek; simp [b114] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b114 : CertH5.Sinz.extAssign p w 114 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (114 : Nat) = CertH5.slot 49 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (49, false, false) (by decide)).mp ⟨i, (coord (q i) 49 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b32 b48 b72 b76 b96 b103 b114

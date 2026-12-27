import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 10939834499) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 78582687194285503361908741))) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 1105927)))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 12645390409731) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623)))) (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 13745036271621))))) (.fork (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 22541666230281)))) (.fork (.fork (leaf 40133852274697) (.fork (leaf 92918464454791) (leaf 110510650499207))) (.fork (leaf 92919001325703) (.fork (leaf 110512261111943) (leaf 92918464454789)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110512261243017)))) (.fork (.fork (leaf 118482109704489460334379140) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))) (.fork (.fork (leaf 15944059559941) (leaf 42332338626565)) (.fork (leaf 42333143965709) (.fork (leaf 81000834017453136196747268) (leaf 112711552966797)))))) (.fork (.fork (.fork (.fork (leaf 119691183116071077963448452) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))) (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 25840603750407) (.fork (leaf 43433863667727) (leaf 87420906365063))))) (.fork (.fork (.fork (leaf 120295719893919480815894662) (leaf 1187857)) (.fork (leaf 9346855575561) (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)))) (.fork (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861)))) (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 117108257235077))) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 122109329903209914249134212)))))) (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407))))) (.fork (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118208171532423) (leaf 122712686017380005652349062)))) (.fork (.fork (leaf 122713866609000723063652486) (.fork (leaf 1253401) (leaf 13745439023113))) (.fork (leaf 31337759301653) (.fork (leaf 48929945346069) (leaf 31337759301641))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48929945346057) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))))) (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 3959676955)))) (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))))) (.fork (.fork (.fork (.fork (leaf 10537361555) (leaf 12550643867)) (.fork (leaf 14698127515) (.fork (leaf 10671579275) (leaf 12550660251)))) (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845)))) (.fork (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397517) (leaf 86322065875085))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (leaf 18144022454295)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 105014032031895)))) (.fork (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209)))))) (.fork (.fork (.fork (.fork (leaf 35736342749201) (leaf 35736342732825)) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 106113677910161)))) (.fork (.fork (leaf 123708011454623) (leaf 106113677893777)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 123708011454609))))) (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29139809902597)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 88255274414894044227608610) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))))) (.fork (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))) (.fork (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 88859811120685952419553314))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))))) (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))) (.fork (.fork (leaf 57727112241189) (leaf 57727112241161)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))))) (.fork (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 61027123585063)) (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 1450033) (leaf 62126769446959))))) (.fork (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751766697) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (leaf 33538661834773) (.fork (leaf 29140480991253) (leaf 64324987412501)))))) (.fork (.fork (.fork (.fork (leaf 64325524299813) (leaf 64325524299797)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025198314593222676) (leaf 134702322573477)))) (.fork (.fork (leaf 134702859460773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))))) (.fork (.fork (.fork (leaf 1499191) (leaf 65425170161715)) (.fork (leaf 65425170161687) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 135802505322675)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135801968418983) (leaf 135802505322663)) (.fork (leaf 135802505322647) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558553))))) (.fork (.fork (.fork (leaf 66524816023607) (leaf 35737953542169)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023577) (leaf 106115288719541)))) (.fork (.fork (leaf 106115288719529) (leaf 136902151184567)) (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 136902151184553)))))) (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 1564735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))))) (.fork (.fork (.fork (leaf 64) (leaf 192)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289)))) (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575905))) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))))) (.fork (.fork (.fork (.fork (leaf 8657575993) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559217) (leaf 12953559201))))) (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 55531042086981) (.fork (leaf 55531042021381) (leaf 97926681115943860034904130)))) (.fork (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))))) (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 136617030250594996665729156) (leaf 136617030286625992707948676)))) (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))))) (.fork (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 56630687948871) (.fork (leaf 98531217821732469624815622) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 137221566956385805480247430))) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 57729259987013))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57730333745223) (leaf 57729259986953)) (.fork (leaf 57729259970569) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 137826103698209809360273604))))) (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 1679437))) (.fork (leaf 59928551710733) (.fork (leaf 59929625468997) (leaf 59928551661581)))))) (.fork (.fork (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114897932) (leaf 130306155323589)))) (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 100949364644900102929465414))))) (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 1712209)))) (.fork (.fork (leaf 62127843434573) (.fork (leaf 62127843434569) (leaf 62127843434513))) (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709085556937) (leaf 123709085556881)) (.fork (leaf 123709085524113) (.fork (leaf 140244250453817950360633488) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)) (.fork (leaf 1744981) (.fork (leaf 46734814781461) (leaf 64327135043605))))) (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 134705007206611) (leaf 134705007206597)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263274913940) (leaf 1761367)) (.fork (leaf 65427317907539) (.fork (leaf 47834326425623) (leaf 103367511432038939215151174)))) (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 122609976631495) (leaf 135804653068499))))) (.fork (.fork (.fork (leaf 135804653068487) (leaf 142057860602721072089546950)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))) (.fork (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545))) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 48933972287513))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 123709622509781) (.fork (leaf 119311441764553) (leaf 123709622509769)))) (.fork (.fork (leaf 136904298930391) (leaf 136903762043081)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 136903762026697))))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 1810525) (leaf 68725718556749))) (.fork (leaf 51132995575837) (.fork (leaf 68725718556701) (leaf 68725718491165)))))) (.fork (.fork (.fork (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 143871470688569400049107100))))) (.fork (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 69825364353055)))) (.fork (.fork (leaf 105785658228184424664186910) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862815) (.fork (leaf 144476007394360208863641758) (leaf 123710025212113)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622460577) (leaf 145080544100153216969933008)) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)))) (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))))) (.fork (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323)))) (.fork (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491)))))) (.fork (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 15369789603) (leaf 15772475619)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299))))) (.fork (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 64328745918563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681061) (leaf 134705544192197))))) (.fork (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451))) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))))) (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 131407143526567)))) (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))))) (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))) (.fork (.fork (leaf 136904835670185) (leaf 1925227)) (.fork (leaf 61030211084387) (.fork (leaf 67627280851043) (leaf 67627415068771))))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 68727060930637) (leaf 110016824868412175078228012)))))) (.fork (.fork (.fork (.fork (leaf 139104127590605) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))) (.fork (.fork (.fork (leaf 149311194236051052899713198) (leaf 149311710749391465442033838)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 70926084202601)))) (.fork (.fork (leaf 62129856913489) (.fork (leaf 62129722695761) (leaf 70926084153425))) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 112434676557187077582389300)))))) (.fork (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461525) (.fork (leaf 2023543) (leaf 69827109511271))))) (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))) (.fork (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593046))) (.fork (leaf 113039213253971786519461942) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 140204310192311) (leaf 135805189939383)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393833))))) (.fork (.fork (.fork (leaf 66528440295513) (leaf 66527500640313)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554777) (leaf 136905775456473)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8389615675))))) (.fork (.fork (.fork (leaf 8523833459) (leaf 8523833451)) (.fork (leaf 8255332459) (.fork (leaf 8255332411) (leaf 8255266875)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980598971))) (.fork (leaf 17114816747) (.fork (leaf 17114816699) (leaf 16846315755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293))))) (.fork (.fork (.fork (leaf 68727732019261) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067049149))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))))) (.fork (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))))) (.fork (.fork (.fork (leaf 70927023743041) (leaf 70926889525313)) (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4260103))))) (.fork (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))))) (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))) (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4227369))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4210987) (.fork (leaf 4243755) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4358447))))) (.fork (.fork (.fork (leaf 4210995) (leaf 4243763)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4243765)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))) (.fork (leaf 4358455) (.fork (leaf 4227389) (leaf 4243773)))))) (.fork (.fork (.fork (.fork (leaf 4211007) (leaf 4260159)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167))))) (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789))) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292943)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309327) (leaf 4342095)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4276567) (.fork (leaf 4342103) (leaf 4227421))))) (.fork (.fork (.fork (leaf 4243805) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4243813) (.fork (leaf 4227433) (leaf 4276585)))))) (.fork (.fork (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4325759)))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4407687) (.fork (leaf 4473225) (leaf 4440461))) (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4489617)))))) (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4407703)) (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4440477)) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))))) (.fork (.fork (.fork (leaf 4473269) (leaf 4407735)) (.fork (leaf 4473271) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4489663) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4424133)))))) (.fork (.fork (.fork (.fork (leaf 4440517) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4489675) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4489681)))) (.fork (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (leaf 4489695)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))) (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4407783) (.fork (leaf 4489709) (leaf 4407791))) (.fork (leaf 4489711) (.fork (leaf 4407799) (leaf 4473335)))))) (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))))) (.fork (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 4407807) (.fork (leaf 4489727) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307))) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11543085067)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))))) (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419)))))) (.fork (.fork (.fork (.fork (leaf 14362435670) (leaf 1794059)) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320)))) (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))) (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))))) (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (.fork (leaf 14227767315) (leaf 14228283476))) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 1794067)))))) (.fork (.fork (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))))) (.fork (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 11543085091) (leaf 11544059948)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12214255651))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 14227767331) (leaf 14228414548))))) (.fork (.fork (.fork (leaf 14362001443) (leaf 14362632278)) (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003)))) (.fork (.fork (leaf 15033720928) (leaf 876579)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))))) (.fork (.fork (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (leaf 95669054717996)) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636))))) (.fork (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 116559775957036)))) (.fork (.fork (leaf 14698250284) (.fork (leaf 123156845821996) (leaf 11543601196))) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136350985551916) (leaf 100067235512366)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 116559910174766) (leaf 117659421818926))))) (.fork (.fork (.fork (leaf 14698266670) (leaf 123156980039726)) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 12214296630))) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478)))))) (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846)))) (.fork (.fork (leaf 15772074038) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14227767355))) (.fork (leaf 14228611156) (.fork (leaf 14362001467) (leaf 14362828886)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794107) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179)))) (.fork (.fork (leaf 1532011) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))) (.fork (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915)))) (.fork (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692))) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115)))))) (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))) (.fork (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 116561655005256)))) (.fork (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876)))) (.fork (.fork (leaf 15772254284) (leaf 13691150412)) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 117661971955796))))) (.fork (.fork (.fork (leaf 14698578004) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 14228021332)))) (.fork (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 14698594390))) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 14362239062)))))) (.fork (.fork (.fork (.fork (leaf 16309207126) (leaf 136353804124246)) (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 136354475212896) (.fork (leaf 1990763) (leaf 1925235)))) (.fork (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 112) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xa508ffe47ff97e990970073e075d83bf81e2e878e03c8870e2e84c243d0a508ffe47ff97e65117e048d039e03ae80ee28ee7077708616e84c243d0a5085294653a3ff91ffe5eca4288014440a240a2603a201d180eca078007b781ee00f8007c147c303e1c0f8a07c6048b032bcbdfe0f7660ac01f2119f6218a0294214a51ffcdf3945f782fdc0bfc194f450f836591b368cfe034281a280d220d8606c781b580d085f4f429a829bc14ee096e04b78421d2c1e06f646f721be14a58413908ee01b940dd00dd707bda3df91bf607300395039b8be2315be0800852847ff22bfc21b45f0204b30dccd6a8688bb42848317cbe808b4e0cd58f7b8294b10a19770caaf4275104200c6a658e0a528ffe44d38287c08b20aff1b70014a10a52df0e429a829bc14ee096e0843a583c0dec8dee437c294b00dca06e806eb83ded1bf607300395039b8167e1062209c83df9334686b846bb233f81a0e067e06938f0b9141e0f5b6d54298c829437c085f7c85a405a70668d0d708966067f019f85ae885305b910b3725dc2167a1f142af80a52d7192f7797bd40f9085a8067d8287c87a351e20a508ffe4647019e8bdc81dfdbdb705284294a3ff912bc053a053b8421d1bdc84e903740e6dac974365919fc06b20294228580a508ffe427482598d8dc14a11ffcded3459b89f500f7884e9057f304c829423ff95f7c85a605a383ded1efc8a160274dacd829423ff9bbb68b372f62239eeee9c10050910852847ff23ffcbd1884120222824b80e920ea743ab03ab80eb254e46f4a03a5dbb92415805fb817e4329e8eb746cb2365d0d988d9b42d202d3819fc0680034101a140ea08e9e434301a440d3806b806c30343c1a6e069e0362834b80d08410e4900ddea8294216a00b4c0b47075ba3a790ea08a16bcf1052847ff979d11cee076803b921dd01dde5e7542d401698168e077a476da3b79142c052847ff2a558b4bc9dfd46cda86de7c7d04f076b414a11ffcde7047f3ddd7829423ff91ffe5e6843e921f540fb018a2ba13052847ff23ffcbbe05e60462301fe1537174261ffe5e3807f701fe41d4c07d10294a3ffcbc7a0fbb4e7b89cc40a508ffe47ff979340ff4867a105959c6829423ff9191c060405ab0116409d209662d2f360c81ffe07a9429423ff9b1e28a0fb205052847ff23ffc0f5289cf784f052847ff376f40a508ffe6ed9814a11ffcde2d47c7891dee84c14a5bbf48abe2ef9a33ec0b480b4e0294214a50b8c8ca747ff2287cbc308c0e060783fd80b900b9703d52273ee19c14a11ffcde072f0716fb1ab9689cf0ca7a3d3d821c3d3a0a508ffe43f821fb1821c194f0274da5e829422e390ca88a5e052f97425b4bc8c4e0627818a40fe087ec4cfa3354829423ff923425d0943f0216a0b3e01ffa82b007fe10625d0987ff818140eaa0fa707fb977987f7d34d023b80a560284dbdf829423ff909d25a5e44b3104f01f7c85a802d303fe9a5463f5abb765dd647d383fdeed2c13a6ea3c14a11ffcddd0478301e484639759ebb9a87680777dda587ff9771c0ff007d1bb4b05286ed20ffe829423ff9bb7c5dbd2ee0a311aed2c14a11ffc84e9ba130759bb630fae10c5dd09829423ff91ffe0445073b839ec1d4c875503ac08cbee84c14a11ffc8fff2ed2a1d240ed00f0607cf81f451f4e0fae10c5dc3e8e7bdda28274017fad2f446840b8c8ca747ff9759cbb2c5d95430283038181e075603ba5d6587f3dd4787ff976410ee4dd8b2eb4877a87ff976251fdedd8b2eb48ffa8294a33eeeb4414a50ca88ffe47ff975d1bad08cfb033e033d80ff20ea703e101f48198e873543740373c82ce0fff2a41a9a707ddc14a11ffc8fff2eb583a9c0ff4867a20ac0285acccd75a41d6f67cea66c3ffa191d759a1e3d325e3175757e0f8807d407fb01720172e5c331fdd0b8e432a375290bb0060503050305c1d5c07752eaa105087df414a50f3cd47e4275028dc130e269c44dfa1b910dca381eba8e052844b35d4287ff81d480ee007f243fadd0987ff974f10e94076903e921f62e37c3ffcba68875a03bc03fd80ff2c1422b1407e0ae93b04f10b8c8ca747ff83038181e075603ba01f100b900b972e160fee87ff9743cba3c5d202e1f03fb8a9123eee0eac54891d2f0528450797465b8de8756ba270fff075381f08a9068f665f380fbbae37a3a5da8f0d1f095970774076b3465ca8f088662c140761ae7da1d441dbe078a07cf81f401fcc07f42d2f373f936d8c8da0a508ffe6d158fba8200214a10a52dcdb4206039e80eb80eff03c101e340f2041040783b7388b9c88c8e067d816a0ae4ed478450789a71539a3bee0a50da451ffd05284294a3ff90a0c0a1f0793a19eacd9c14a50b8c8ca76e37a1740188e06240312819681d5e077607c703ebc0cac5c8207dfb05601ff68cfb047d014a5143e5ca6457b972a90b3c5cb9021e014a112cc4a9545a703f5db918d1d20a528a770843a1700938c86f646f72420d10cc06e5037401cc00e5410621a26065287efa16907060d50f9371052847ff2116415fe043c04b30d2edb928908746f7294b00dd00fd7439502cfc20c45c8c209c8fdf8294b72401fbe85a49529059e2e4603f5d169caac2b91208bb422719cb83452345d19fc0682033f01b100d7524420a508ffe455f171c01ff6867a280822cdc168e1e0247efa2858192e86d9436e233f80d0a067ea97105a8a02104004487a14a5b87c84080205022380e8a074803aa1697917de4b42074b37124b8968cfb02d4151e110cc05284294a287cac66269c5a9d81d39539a0e9f4890225981d0c8b3b068ba283c08eb1d220a50d9f11ffd0ffe457b830ecb88859c61d6d0529467d816a0a68c8529450fca0082e32329db7fc8b9e06070303c1dcc07c403ea01720172e5c2c03ef370bd0b51426e0a508ffe6cf807fc8294a2af882b007fc467d814a10a528ffe457f8259808781e2103d52637832d4b4c405f7867c90a60410742751703d210ec1391296110ac1fbc87ea5447dc06a08e921d554d485a405a7033f81fbc87ea433f014a1698819f242980f0b9abec0d2648b690b787ff36fd10ec807b903dd1059c0a508f776bcc2285ac9fd6e2d157c5bbb020021719b7d88a7f02a048b2ad2f2653d1b2c86cc46cda33f80d0406850345034b80d08120108ee5bbe857d01001121edbd0111936f1808d4046804cd81035123c85580563a215d161c673a0800847e023a063e9081a84c202a4020ed158e8b264d2b04004487a88c908d404680206a247908ac62921ffc8aff18b6373382002243d0a528ffe440b8118008c208c6076790be8b4bc877945f78653d0bfc0cfb06cb2365d0d988cfe034001a08143e069106c301b140dbc5b9a2994a2bdc3ebec42b64dc4aab8653a2cdc0b480b4e111921db91db4856102b1016250b2c8594458b219c00ccc40fa0800890f6db02205c08c00461076781da9b4bc85284294b6dd90a0c0a16050781de50ec48cfb02d4127304d3951e20a52db67467f036583bfa0779467d816a0143e5478534e2373d453606e806f74a84834896d89166e54784433474d829422598483414a11ffcdb58429f03e59ac4207da433d59cb8294214a51ffcda6c45f796a580f945165459b823e8b6948506050f8bc06d48414a10a5289a72d922257814f405350537829dc12de10874b0781bd91bdc86f86c1901b940dd00dd72d4c01cc00e540e6e269aa8fcc0b480fb743ee36ca90f4a85202d9287b0829436c940f608a0f023adb15ad4e298c829436c850a6560ca0a52da98269aa33ec0b480b4e03ee23eddb5945ae403d8211d6d834276c0f4ad6006a9d957d87868507707db360e119fc069110f321e697d668af7aadf052844b30276c121e852842e3357d87868511348d8221bc10ce067e467fa341919fc0680068381a380d220d5e06c301a781ab40d5604832275c08d0091e429086bcd14cccd5326e11ab8827c16b80367240cd0f350529429a014980f4a86546d6c16af1b59ca6320a5088662d68825987d36a8246a8d879a832a303edb58c86e84699052844b30f0d0533414a114be0a560507daaf843d073fd0dc886e506fd81cc00ca0850106430a6b826cc2e397b4e065042808321813fe050204dba37ed0dca07090394062494b041e95b04e91b06c30033fd0d0006a64527052945c72195168c65a9c42930331d18cc065042808321831241366171cb4596a8b21345a2ec14a1142d654ab4fc51656a4602cdc0b4c0b47b51f59c6b511052844b3086d4b06459c607ed36a1c3f8d44d985156a11460c18ba9a7b51362afb0f0d0b4fed8621eb54a665041040042e3229fc0a8005286d39216a03bfe87d9450b014a112cd64c21ffcd4784433141c01f2e8afe4d3d040042e33697914fe054003e5369800fb285a82a3c2219831749a7a0a50da391ffd59ef2d2ca22fc1cee0ebbb3e5052847ff23ffcb4788e7a03ae03bfc0f04078a078ba1e380f2241040783b69250b5169160a508ffe6a3c36910b3e03c9e0a5085294647033ec143e269c6b93b2732065568e10eaa0ee79947067ab3d50fff2d1a03a980ee3634e0a508ffe6d14a1d441dbe07d003fa9572d157c55f9433d59e882002243d0a508ffe6cfa2118008c2048c03b203b3c1ddc5a0f03bca19e882b042fa6d0816808a8f08866050b11d3582ae8afe1d060ed7859baf928294a323819f65a08459b816a0a9f61daa1ffcd9ff03b53680815f646d8a8490af702c01529c76bc14a51ffc8abe057f967d559808b3f255123b690a74d0c28db14e4a6aaf67ca0f933c429972e6821d6c867ab38d0401424421048125c073eab9f0528450b59e587dd35230b38d57e6191c563705c7219511ffe41582ce596731175e060a060b01dd41fde8fbe6ce829a710dc8d48d1dfb01b9467fb6726a91a3bf62b92a16987eb4e68ace341da40fab671a0fc88fd6438c9de5829423ffc142c59b343a881e280fa007f247f301fd41f74d17c459b82d1c0b4c0fdb43f42efd9a82477f60b8c8ca747ff23ffcb3328b9f06070303c0ea807c403ea03fd81fdc87de6cd0a2feca2ae8b37b1b521f02ccf3416a4db5455d166e1dfb5444a219ac74d66551cf40f076bbe877c87ff966281d4c0fbb6ae8a2fbc3bfa86cc4341034b8240363c6134e04004487b6549088c088e03a281d200eb00e964294214a51ffc896620baa2bf80e98d07045a38e6751d3e85f80efea36591b2e8d9a467f01a001a0e068a034f035681aac08b64433073dc13b6568a2b920275c1cfe84ea051b8261ca4da1c6b437401c080e0a0e1e1fde829ed1d0c8a3f26d1831de7a2c14a1171c86546c9fa1768189c062803f0225988302593903f3352154d3886e44372838ec4dba52a00fd955d96c97a1b310d040d2e090095745b25eba4a06cb2366d3aee0cfe0342963d0efcd63447a3c77f6ae8c14a11ffe5478459b9647d0a20074503b201ee40f84d79842d302858aba2ba4a0f7d0fff2c8e35a283b8c3ffcb232d68a0f83052847ff95a281d4c07d12c77964381ecc8a0f1cd022fbec78c14a11ffc8fff027c0e1510dd00dee14c916405142c07fa43d4a2bee2b043ffcb1f807fa5cd021812c78d574574941dfd589fa36591b368cfe034281a280d22068477cb0fff2c6787a9829423ff90cf405300c54334deaf1c14a10b8c8ffe47ff82e780c0a0754077303f981fdcd478459b816a00ff8867a029423ff912cc0afb0cf921b492520bdc61ffe57170f5358cf47d3ba4a8200214a10a5285c647ff23ffcb12e867a211a214f814fe054002a081d240ed007b907cf81f451f5c589e42d0162800f9cb966443301e6109d458b107af21432babc14a10a4004751a9fa1b110d8a8d8e467f01a000d0a0691035901aa40d5c0906453328c766b1c3ff9168f62721ffc9dff2838151e11f2e8866057f266a87ff962450a7c074a03b4958783e9414a10b8c8fff2c1881fe41d4e077203e101f440fe407fa6c191578d3c425489459b816940fdcc7491e1a157d8a0ee0fc66c2f221bc2360867e467fa1a1119fc0680034281a380d220d5e06c3035681b3658624290011d4abd00a6666a982419aa764dc1174d58602bcd57be82e322f6abedc243d091085294653a19511ffe28204348a1a49abde0cfe0340036e80d34583807b323ce909d40a3704c38d16d0dd00dee038101c140e6a04de1f5a91d48137c84984663a225c09480cde048f2197108d0bbaa121e85284290011d414ccd53babe158291ffd0ffe6c1321da00ef0077a6b6922198b0508c3ba32f49ce25de0ffe8294a2e390ca8d81d46270313c0cc0075a2b0307feac0d21d481f3f57e6b02458142c0b15e62bf7c14a5af263ade0e9207b9aff105284294a17191ffc852c061d862a1186e519746dd236ed1b7c85ca05cd01f6519fc0680068395c9d1b3c06a603520143417fc8f5e4264902a820021719afde8a7f02a001f650b5054784433396682e335230a2f8d5da44d3944d8166e0b4703f8ac288abec3c342be1a2f686f308bbb02ef15f6c43cc92f6afb1086708d826abc4cf4243d0a508ffe50f321a450d248d26467f01a000d040d3b035281b841a2e099e42290e169117488b6430e044dd410d5e58af3457be2b5e95a2ab174243d0a508ca747ff2219c2360867e467fa1a050d088cfe034001a080d0a0699037001a780d4c06de06cd86f800cb8d79c429502918123c846805af0bba908b404e4430a830d8a9f219aa20249bb8abc941b2097b21e683dc952303e4c14a5af2487d9450fd7278294b5230134e513607b7341dc0a18269c47e721b911b9e8dd643d021b940dd00dd706fd8381c0e040e57026f562b8200214a10a5285c647ff812e0097204ba04bb025dc0e7c0ebb077f81e080f140f1743c701e44173656942baf83c9d19f605a82a3c34e7510cc050a2b951227426b414a5ae90540c45a381e21ae9c0efb428657519c2a21ba01bdc0735084384022b9155a28ae4857221ded052866b1a14801ab6868206a722938244214a54d3886e446e7a1ba50dca06e803750381c1c1c070d06f701c080e6a07060843813782010050e077b213a8146e09871fde86d54137c89da024c224fd243c14a51e4e850d055f016a2a44ccff5eb0414a50a79573a0a5284ea051b8728870a886e8038101c141c3cfef60b520887a8f1052844b315ae110cc0877021e021bc10ce570b078383a5c0f955a46080085284294a3ff91ffe56f34206012e00e7c0ebb077f81e080f140f1743c701e44a8f08b3702d403c9d0cf40a161ce5a14eab4542e390ca88fff2b7321768176c0cbf033003eb80ff2d47842d4157443ff43ffcad7456762b6da14f81e0c0f9f03e8b58dca87285a80fb30400664b810350d028682036f062a0ad968c8eac410401424423ffc0828049503b9216a2a1cce6880a508fff2b61a1f49a13287da450b39a787ff95b00aba21feaa0e28b372b5e5620ab4605298294228594a2c3e9c317450a6ad0ed6b543c756838200214a10b8c8ffe47ff95a3d097004b9025d025d80e7c0ebb077f81e080f140f1743c8904101e0ed6942b20219e8142c1867459b951e173760785457f0307837d01cc94c68a5ba857b8160091321e16992e1b38abb1040042e3358e5527c14f0ab9b52220a528a7729369087ab3215a11ac6ea93ead048fa7549f040042e3359d8549e8a7e053f83eb8acee07ca518f86d142b242afab38c100509108412049701d26a7243ffc549e853e03b403c180f720f9f03e8a1f650b5056362b22941c07cbc10010b8c8fff0206012e0097204ba04bb01cf81d760eff03c101e281e2e878e03c8904101e0ed64e2b2022bdc31d442220a508ffe433d0285830ce8b372b2281e150b00e8c21ffc8afe0c750188931a496ea0a528f27467d816a0a73a8528428549e0853f81501cb343239cb4414a10a528530a9170b4f2a1ca9a711b9ec9c29273052943d0213a9e5ac14a509d40a377cf9052945c7233ec0b50562142ed158094aad57eaa464d55c134f58760fb157ee0800890f4294a3ffc734088bf0230011841d740764076783b7c0ee28ee7077701da90ef28a1f02d4141c0a6528ed7457bd4a7850f833ec0b5006506a3c2e8d8398414a114ccbc2b4359211a989cc1f690b5142661ffe07f26a4607f6834aa34b919fc0682034881a05e1746ceeaa7414a1abd6852a0523d5798487a14a1abca299a0a5084750290552a8ef5d52a8453d52f8294a3ffcabb407d203f901fe90fd28a1f05a7d4898f02142668be43ffc1f768f9607df03ee81dac07e0ab8505286a598ffe875754e4880421cd5a4d61cda0a508ffe6adf83e581f7c0fba03c203a58468a51656add22bddb1d414a11ffc84e9057f8c5718aec1001121e852847ff22cdcab188744076383e18122c0f7660ac01f2109d20aff02d202d385a728f7e47bda2b6c36d61b7504b3010f032a886b8435ca1ae91aec8cfe034001a081a0e067e06c381b200da20d1706938dccd8ade853004530103508d554360a508ffe4274954180ed407de074b014a11ffc89662abd075dc3bf28fb745a7134d50cf40a1673e34d38733d0ca74348a1a4919fc0680034a81aa01b740d5713541dc38244214a10a52d51d2a95028dcaa3607b045078f0d014ccd53b2a97a1290114e554e467f01a4443849a0d4483233fd10cc04660340072881a6e1087024c225595dd085b402dc1a0e8653a19f80d4406a80356036e835aed51911a1a46c0137409d7089a211a80cb8933c42c903338152c8c8a0a508ca7423401468120c8691467f01aa00d580dba04eb8baf889a4243d123c9003034aa4b7de17414a1194e8509046b0f0b414cc8906428c814600d228cfe06dd1546432e411d40f60b45b49e4d4f48487a1a541a6cf53e08028dcf03950a631082c90620268345788312a354843c10010b8c8ffe4311222ed106e1f11784b0ffe60ac154050ea80aff5e0104004487a1164a9f654e844474b428200310b8487c1719194e899e05d32403ea77cd16d0dd0070203828137aa77418b832e414a5146e40cd44c38fad48ea45f369a6a85aa02942259a57a410050910852847ff23ffc104c08270222812580e7807460753a1d580eb2075a2a5ba2cdca98ec158075ba1690169c04e9057f81d411d3c9b7c021e062a1623414a11ffc8e9742d402d1c0b4c0eb743a823a790cf40a1614a52d4100db88685034a3c2e829423ff909d218baa965067a733f052847ff352340e9aca96074ba160095d65424075ba19e983dc14a1a8f088662a4ea14c00a6418a846dd233f80d2212060a50d49903bca285a168414a519f605284294b2a3012cc5424450f89a71539a30db45078762a65cbc0b82d4517caa3c2287e537529baa3c414a519f607fe2011517c6a3c07e087ff83fbc0ff207f22a1c8fbb8294b48481ff4879e450f813a9e82c14a10a528b8e432a23ff91ffe5439462303138189e066103ac01d681ddc077803c881f181f5c0ff603fca13a49972545a457b816000fccc18103ff2287c12ccce6e0a528ffe6a2aa25780a7550ea0a5085296a28a287ea1e414a10a528ffe43ff306040fccd446453b014f012cc0afb667f05296a1ea14180a1807b6689b0efd80fd885b162d5052847ff2259815f6ce6e1ffe52942a06214400e880746076381d941dfc0f6f03e0a3e180f8a11a1029423ff9a58c54222a1201f210cf506220a528a1fa65305284294b50040f908cfb2559014284e1c271447bf21ba093800f7b459d8bef934148d9646cda33f80d0a069103423c2e82e323ffca7fc85d002e883abc0eb20776077781fe1234340420a508ffe433d4172829421719194e8ffe47ff94f19173c0b9f06070303c0c10075403ab03b980ee807c407f7305bc1f8e84e9029423ff9a7c6867a29f2105ca8b0c257a82d414a50ff88cfb29ef2eefc294c3ff90af82387138a26c184e1c06e807ef2393c2296c9c002e222d680fd485b8059d8bef917de0ad6456ba15500a880570480c0aef829423ff91ffe53464677819e80a58052e0298014c40a6418a8595f836e90dbc8dbf467f01a080d0a06880348834fc0d0206cc034c14ea10e8a0e8e03b314b143e1410010b8cd35169b094d9ca73884b9025d03c9da73a887709ad53900a53052969ba94e3ca72a539243eca287e9abc14a5088a53861d6d052969c5a287e5dc54e083414538529c483adc0ef33c420a52baca439e0287a4cd4111462b8c16fa561040042e323ff914fc0a7f02a003a3c0e920ece20b783e5d0af808774bcf0529429d14da5a6de8749250607d9a9aa29c510dd04f47422281cf2652d4ca41d6f41561ffc88bf073b83aec0ed00afb99410529429c8269ca6ae535a475d92ee0793d4d55117e0e779949076825dc07d9a5dc062e81d6c077999410fff075303a9c0ee20772078b81f440ff4d17e47ff22bfa65054abc23420401424423ffca64e8412022281124112c0496039e01cf80e920ea74e7bd335857dd21284d394ca41d6e8528450b147e5a5de86e8071b0e6b41d3c89667d6d05294647507287ff94b08a62e077103b903c5c0f8407d104d394c61191c517e47ff22bf88ccc8c361ffef036080284886965a22fc118e0465024a03aec0ed052e803b6273dca60e9008439aa1ba2977c14a10ca8d2f9450b0283c0ef48ec6538a2181096e406e81462a32990e6a687a78e4ba1445f7877f50d988682069704804a5d83a4a1db70dfe038a81ca9dfa416c40a9c0b1e53f20ad78294b4b910a74418178e5052960c081de919f60529450f82e394e289b0603740393c0e6a114b42e22181031308ad6456ba6b180e6089b7426e21b940bec05e9518352c52963014a54e4a1cf79335505b0a530764077f81ee68be41001121e852947ff81024081404460447039dc0e8a0ea6682d814a54e4a052964cd2287c82f83ada504a3ffa0a5289ce029e014e40a5289a70275039fc45360ef603cc03afe95142859d2554a700e814a7e7494e6ca1ffe517c03e13c10a94c106044e66d295a1370fff07471458c3e152ee075bc14a11ffc8fff057b949fd117e0e77075d81d940ed0077243ba03bbc0b00076c42749266c0ec28c2f022a90862833c14a11ffcd1f802748243d0a508ca747ff949a10a240a2703a203b1c1dfc0f6f03e0a160087a61ef21bdc8def437401ba80e54e1120b8c8fff292ea17400ba20eaf03ac81dd80ff08ffb44d3d1618200217191ffe5252425d025d81cf4075c078ba1e340b01474a0800890f69021492508140446044701d5082ea3ada080085c647ff948e914fe0540076701f451f4c080f02e502e680b000f9764560528829423ff91ffe522f477303fb90ff8c13502c0019e8a0b43f1e0a508ffe47ff948550ec8077143bca16000cf4229b04b30285839ee52184843a37b91bde86e8037501ca838d6a9de19e20ebe87ff2d4290bf106be1ffe517c03fd210010a50896617b2a77f51b2c86cc46cda33f80d0406850345034b80d08cdba0a508ffe47ff811140e7807490753a1d581d6e8580033d106043a6c1005091085294647147b90892044a050fb5548294a13a83a0414a11ffc8fff28f1a14400e8a0764077f81ee40f8484e9a2c7052968e1233ec0b000a1f28e3a273860d4040042e33474509740976073d01d700f1a0790254387858294a8f10a3968ece03eb12a0c7cbcbc0c0a52ac86114dd17c88d0947110f8b3ed69334c9c6210f05284294a3ff91ffe0fee03fc03a980ee20f1703e081f443c4204e928cd2257814f40a6f053b9465c939c0ffe47ff883d90dd00702038288c35185e04552299a13782360867e467f03ce90d1406d2022e21881112f08a64e662f6545f7d1878294214b00a5c05300c542cafc1b7486de46dfa33f80d040685034401a440d02069899414d43136d81951536028c05ed3832990ca48c6642a90fff1ded8fc6a8b2a3ee9a2d2516827a5a1c991c9e86e5037401b900e5007150294aa77899788ad7429c8ad850aa4895aa0c6858003f13266e84d5457d1eee89a728388f4682942285a8abc14a199725102457b94559a2b0850aa13509a72838cfc18294b4448a26a5138453b014f019f61008678821cd10e6a86e50374037ec1b9e072a1b1d22fbca26c1dfd43d8236590d98b007467f01a0810cc068a069704805b8bc14a50a1d427e17df3d0e0a52895e053d014e814ee1087437b237b90df0b63a437281ba01bae0bef06fd8373c0e540e6e288d13c419e861dfd43d823659600e8cfe043342c5a4dc083d98a26252c03ee221981f6ea88f94cf05284294a141814be04592883a29dc12dc0a160507915867885427d0a508529467d8285a7885426c134e0528684f23238142c418107db214a10a5289662862a29e80a6a0a6f029d029dc210ecf47437b21be10dd006e506eb8373c1bfc070a039501c981cde0e6e2864ae67908028b8e45f78e9283bfacf4307dba36591b3687b0467f01a140d14069103420ef940fb8b50f1df00177152ea04d1020b2131826cce67917de4f43180387b09ccf212210a528ffe45f78e9283bfacf4307dba36590d988d9b43d8216c419fc06820342814300d10068a0348834b80d083be508d801f71a13e90084883a39b916f60dd7057d81be0117688ba424c21265a1ac6ce64cd414a59e208a1fa0e909a72838cfd58200a2e391ffe0542054301ee80fa007d247cb332e40a5089a727eaa2598a0f207cc42c0141f00fb4ba34450b0e92817de0f9b4567a16c40e2ab17b43744f478294a33ec6a929dee0a50896607ff22bf86703199a0a52cd2e467dcbb8a808506fa82e0529829423ff908b20966283123f98a0cc8afe2119466683f1216007772ba379e970529681614110a0aed05a07e3a1601d15414ea82ac3ff915fc4fbc33e50ffe6119d0528294a29dc596b3d1e0a52cf10467d8287c96b48af702c0119980a528f364275114cd95088866938d052943e2108d00f928a1f0294a3ff90f928cfb281ca2bfa333414a178868f7a443f011084d38ca6e42c001b91141e06e503d72389df08414a10a528ffe4677819e80a580530280f21f100f928a1f25370f10d15fccc1a0a5285c64653b32e5181e060903fe2287c97708af702c003f1d08aa32e209cb05284294a1719194e8ffe432d03e380fe805c902e60195839ee4ffe44b3029dc4fa807e5457f4aec829423ff912cc4ff44677819e893348ffb4843b276e4e3414a10a528ffe67ef0421c9334a7d4067d840210fca8ffb439aa1cd915fc0a161fe021ba00dd40bef06e781ca84d393f5a1bdc8def437401ba81b9e072a134e0a7786df471ae0a50cfc1428302978142c07a407ab81ea00f540f460294b3c4119f64fc6151748758294a29dc210e8dee5cdba30483d203d5c1e8c4f9003d54fb4836921b5519fc0685033f01a540d1acbea46092a120f50052948d0932e49f4a8a7a029d029dc210e8dee4374083d84c9ccd2e42c04f9c975c014a56a148bef27cd93e709e208a1f1517c99aa0c087a68294a29d80a780cfb0804334659e86073560c081ba06a101ec610cd3e3651468468340f052967bf2273814ee053c029c81ea00f544f8325018f5a829423ff90cf4418113ea07a68294214a51ffca69c43722373d0dca06e8038681c981bdc073527a8a2bdc0b0011a127b023f981f8e908708041266912cc33c3450f81a350ff88685033d01b54cf953d790f50421e09108529432a33d5116ae05ac03f122e1985860cfb0fed052948040143a4cd53d1c9e9613c748a5a402039eeb2be0910865445ab816b1d1d414a514f4a07e13f4a31009f90ffe676aa2cdc9e208bfb0efea19201b2c8d974366236691b368cfe034001a081a0e0685034401a280d2206b2034f035681a5c0d560342048049e24090f42943060423604f1617e3b3c6014cc852124df8247913ae049a0fedad2f445b414a10a553c4e080088e702392f2094172fc7829421482786c1ff80fb40ffa9a5d04004487a14a11ffc9dfd45fb016800c900d9646cba1b311b348d9b467f01a000d040d07034281a180d3806b2035a81a981ab40dc606970351c0dbc0d560342029999dc009d7027e244d1133404800239023f8081a891e424e013081076c181152f090f42942329d202a0518032e24d04123c89ba0673a12a4272c1001121e85284294a3ff99d0e895e029d029dc210e8dee46f7a1ba00dd40dcf039513a610a404e9d4efea2fd89d184e1506cb2365d0d988d9a46cda33f80d000682068381a140d1c06910359036180dac06d906ad034b80dbc0d56036101a1014cc89d70583935c89aec851a048f211c809088906420c046c83ff01f681ff407e1534e4cc187ad277f51b2c86cc46cda33f80d040685034501a441a5c06849d174e159b4721c248d8011c856a2ac0e0800890f429423ff99c5a0f5a4efea2fd81b2c8d974366236691b368cfe034001a081a0e0685034881a640d640d86036b01b640dc00d5a06bf01b281a5c06bc036f035580d84068409009393111ce0475023901035160e091e44670a28d08324e540533338540a34093b02c4cd7682942329d0a540522027d076050cb88666192f04004487a14a1194e8ffe47ff81211120c84180206a109808484e2e4295014880a42065c448f2233c126e09d70feda31dc191e05bc03352b97418740c3618f0857aa70a9a4b82942148073464e00670a936699bc08475046b0f0ad120c8518028c81a450d248d26467f01a000d04069506dd0355c1ace2ec34217090f42942329d3bfa8d9646cba1b3119fc0680034101a440d6406d906ad034b80dbc0a66480a814600cb89df8123d04004487a14a11ffccd9426ed937813bfa8bf606cb2365d0d988d9a46cda33f80d000682068381a140d2206b2036b01b640d4c0d5a06970351c1aac06840533335d913af35fa0ffc07da07fd01f853c0934560a5085c666cda164408ea4d6166d1936c034143c3408d8221bc14cc867e467fa33f80d00068e0348835781b0c0d5a04833354c08d0379845df01778785c8867067fa341921e086800683828d9114e0d3706ab052d512ac89d702c9113486cb2365d1b348d9b467f01a001a0e06850348835681aac068404ebcd678efea365d1b3486800683835681aac09d79ac73a4a03ff01f681ff407e143f8a2d1e68cc36e91b7686de467f01a000d04069106ad01a040d5406cc04eb877f40ffc07da07fd01f859a329e0445a39359d08ea1fc60a3409ba048f26c9108e4099a0483286202424329d0cb88630031c8c9782002243d8218cd674212823ec08e4040d448f2106412761626080089064faa211a8d26c11d418ee44d20a509a3d024221a450d248d26467f01a000d0406a803560361c1ace4d5014cd05c645ed031e827f41719194e9a5344eb86b5d17b41134423502e9945e20a9602ef0a24c32e41cd50e6c86e8037501ca8437471ae0a508506050783db97108ff5e3150c50c597886dea69807e18900847700a508a0f82910ffe457fbfea8294214a51ffccd19429d029dc210e8dee46f7a13a40dd006ea265c8373c0e544d1c03f0a2bfdff4c9a7038d6a9de9981052847ff333b109d24cb9267ca14189a14230621dc24021613e8735439b22fbe662414a10a52a69c43722373d141e06e5037403db91c0e070d06f701c080e6a07a04804013a9fded33b94d388dd646eb8395c53bc4cf007e72160136843ff915fd33926a148bef99d742411ffd0ffe667222bdc99cc27c45f69269c536821788294214a599968866266aa16001f9ca69c46e7a1ba012cc49f8039a840200a1d0dfa0a50a6d4534e2373d4da006e807e7225980e6a459d99750529665fa29d80a781008439aa1cd90dd006ea0395071ad67881e820a52a306028743b88200b32a05c74402145f414a10a58052e0298014c83150b2bf06dd21b791b7e8cfe034101a140d100691034081a62652437f80e2a072a53dd1a0a75954ca20c5d2f6587ff230ec0800890f5983046c0117688ba5a1aa126820d09b4a0802852945c723ffc082a04bc04bd012f81cfc075e03c083c580f188f1f079302078082009a7261522fbc989e4c734647033ec143e4c7a14fb01365685b2a12166e05a805a7016900f088f0f65470789829423ff90f28867a20ac077f50f088d9643662366d19fc0682034281a281a5c0684262fa16981e1e920174950529614a12ff10a740a76090083ff983023a4a08d801e191e1e854e02d8817157450a4020a508506052f8a5dd0a5085294647033ec986e85a802d5016900f088a0f03bf330e0987a89d695e904d946fda1b940e12073452e50af782854bfc457b905080a52ad99447d119981deeaa2f051b92319096c04b435df4c17029423ff998400794433d105600f08bc0b16cccbe38294a323819f60a1f25f6a2bdc1df4c14223332d99829423ff9166e4c022606a16a00f088966021e02bfe09c414a11ffc8794433d105600f0885a605a383c3d0f12bbee7365052842980a5dd0b500784421e2c468294b2fb519de053c067d840210f28873460ac01b940f088dfb026ca2fbc83032f8e0a508ffe65ed01e510cf4415803c2214a597c4272687713a140f0d0529453b8a07d0dd0418106ff01e198f0ce8520a508ffe4647013a40a50852947ff2269c97760784430212f140f0c8afe25e3229dc35a28efa44330259a299cd0be43ac14a11ffcb4214374037f8136c8866077d2259815f714ce1ffc8aff0cb28efa8200a12210a52845925ad211140892044a044b01cf00e7c074603a481d58103e092625b5a257814de0a770c5d12e8482843a5e157c4ae7656589c510dd00705071b039680e6a4b90257422e390ca88ffe430d033580bcc309a0a50865465b9129a8735a28c54663a3a7918dc0640032081d411d0e8b3b0507811d40e84cae948d8219f919fe8d06467f01a001a0e069106ad03558120ca36522690730473321b940dd4072806ff81c59dfa43ff982780e974d830181015f6052844b312d8510cd297e44048ad64374015501c9e05c442dc4ab5a57e1231996ac306a968104004487a1024081404460447011200ea82a1e03a0b2d081d2c9b06134e0181015ac98ba02aa08eed26d6970e1ffc8aff8a054b1f02002243d0a508ffe447d0259896268abe057f810f0965a88170230011841dcc41136215adff58ac414a55e04040042e332bd114fc0a7f02a00203c0b940b9a134929a3543fe418a080085c6425d025d80eb8078d20aca69e04d3806041382262ea543c10010b8ccb06453f815001d9c0fa6040781728173407ca4d3c09a71aab46ce534f01b06134e01810440486e80c5d0393c4536cfe6210ea81f437c21ba01bae072a0399039ba577c3ff9157c0aff209f810f1a5dc420d20c445170ca5331b950d052842854ab3a5330484827007408294a287c0c082d32465321ba00e608e6643928393c0e6a06e5037501ca01bfe07160294a2e3911f44ac8453b92b2c15ae8ad644dba13710bec05e90bb9052865372283dee3c452d0b8885b802942195112cc4ab403a6ae6ac16fca16a13c6219d031860e874507929b815ac855419f80742856dca7aa54685288294a14e40a752a4e0a528a1f0841892f654241001121e88bf0230011840e780ee62089ae092215c14a5953a88bf039e0287e54cd2a5c3c424a9943ab2f6597df30422215c1dd1abc41d5a0a14c1ae4cd4b21a4cd414a50e8c076503e28287e46350438ca7c259a2b341001121ec99b42300118636c522643be414a509d5041e210f231a0800852842e3229fc0a800fa6040781728173522b20a508ffe422281cf00e7c074603a481d580eb2074d42749266e52f4219894ba873e03a4ca64832a2335c19ac2bba8ade8ffe457dc9ba829423ff9134e0966057d914cc3a1519983a1414a50ca88fff2529a33ec0cf80cf603e10331d736e1cd693b2c9f724eba1ee494948af702c003de9933728360a50852945c72269c766a269c4221021f80dc886e646eb2814912cc06e506e70375c18dc0dfb071381c980e600dfa072b83299942c07be6513a321c0c8405dc45e789ded0b3005c4453ba99687bfa2cec511e3c2e4348a33f80d5006ac250c0276c7c2009d703d7211d422683d1a1ffc8afe8b3b0b8e47ff2319c0bb885f413bda15381ef48afe23330f468843aa07d0df086e806eb81ca84094ad324737451782942259893fe39b893b50af702c0127709334a72e24fc114cc3d34cc199f2410010a5085c6425d025dc1dfe0966030209a716a76245103722373d1bac8788478721b940dd00dd7059d81cc00e6a0e57819104d6469fa33f80d4b037a210eb9b71bdd1a784d390fff03e1018104d3886e446e7a375940a486e503740375e4e5414a112ccea9e1b9e98b4928d0730039a8395c8a2e329a0df0a30446eb839b936dc1ba00e6a9b6e503e88860800890f4467811a477b8247a0d228cfe8a3f0529429d353c829421719194e8ffe46070303c0fa805c805cb83f1d0ff8867a20ac02fec187c87de589101b491b4e85801cf2233f80d040b37033f01a541a4ca2fe8eac3ffa0a5085c64653a3ff987708c8e2463217400ba20c470312018940c4c065a075781dd80b9205cc2485924bc1f7e8966057d925fc0fca858013682a6d87ff325ac82dc32e207aba1154185e41b4429423ff90d148d174346a33f80d04068503510367c0daa0bfe9291087707abb14e50d148d164346a33f80d000685033f01a880d4a069a036a83ff908aa0c2f0200214a11ffcb2c944dd0113809caafcb4295014b00994062143102103509a808ce1095a2b7824f418850a584332171c865443722375940a486e506eb832180c820730072b8177141ac331e0dc88dcf46eb281490dca06e806eb81cc00e6a0e5747010ffe455f02bfc0a5088fa04b3010f0921a8528608c83d5d5f7cc53945f781a291a2e8cfe0341019f80d5806c4035d124401fbec108227d0aac00f6a8fd745078a6fc89a415540800c8e50b2d34bb6084347592d983efd920007e542c08a73943fe26d00374037f80e64d58a1ffc857e020023ff91eaec11917df22fbc46c8c4f7208403f7d0aaa0c2f2471a48050d2a86964697233f80d000682035c01b140d02059648ee011d031522b1e91c2854591ad48d548ee219f919fe8cfe0340036180d8a0596447d82c5888e83f5e158e86b846bb233f81a0e067e034a834ec0d4406a503620349c0b2ca44f223904858200214a10b8c8ffe6455921e10a7c0a7f02a003a3c1d9c0f0607b783e98101e05ca05cd0862c9160c2c403e528c7db78c14a11ffc8f97457f02599326410010a5085c647ff212e009740976073d01d701dfc078203c69056509d322021a7e8efb467f01480d7e4243d194e8ffe422a830bc5f9686a543532353d19fc0680034281a280da4069606dd81b04311618a8022e21881089c0c1e02b708f8848f4b2d915ee058003c2a1df108aa2f09549ac279829423ff909d2040145c723ff9885047e542a102a18150e0bb703a403b3c0fa8041102eb1218115ee2cb3437401c5415f4277b1f2d2f6545f792164596686e8038a82b3e3ff414a18ffe07cc609f905981f2c89661983120081f3cc81207cdb20e48ff0886602b52389d0e2a8716471721b940dd006ea06eb839781ccc07000329226dd0f32864642809cfe829421719194e8ffe466f1208d10cc33c352f4916751a2c868d432e229680d000685060f01b840daa0620526202f59302414a50ca8856a438aa1c591c5c86e803750375c1c3c0e66038001949194c84dc433a813d053dd200d8ff0886602b52389d0e2c8e2e437281ba81bae06fc073301c000ca4a8c7136f47eb0ca9414c02942259a3fec160082843e5a827e330607cb31fbd10cc33c3434521a3519fc0685035101b54137432cb0f49065442b52389d8f1c1c5a82aa231b0663a1cd10dca07306323040145c731d3d0978097a025f039ec1d740f1e040f010400ba80bae23c0a2bdc8f2e078963e6abd9517de04d946ffa1ba81cccc6461e1eaf65429422fbc8f1204d946fda1bf90e0086e506e70375c0e220710071711ec48284078456cca1600154e055e02b52219812cc330622ceb1a2077d43ff90b02058203c321e110a8a05f90ca7a16700aaa0d9646cba1b3119fc0680034101ae00da4069e0353037181a8e06de0563a62a084b43bea8f28864023c2af6597b2a195117de04d946fda37fd0dca06ea039a03998461e331e1ffc85fe20b32d9985f784d985f7819491ccca30e09b32cb3437401bc80e10070a071301c8411f4475703c22195153ee8bef17df22cfc0b3c0f0f43c4b1d6c8ed60cc743192864832a232e816f447550320017110e4c86e5072d812211ffc861a055d82cd911ee8957415107345aaf21b9416cc778e0c08a7de15fd059a0a52864102930a078294a14780c2426fe8a1418ba8e8f04004487a118008c2bf1e756e682a22ec12120800890f422c915b58e64844604470223c0ea823bb434521a3519fc068506dd01b5431502cb642c001d3165961d060800890f429423ff98da08460023083b9812cc2cb64302016001dae8760422a830bc63200528475f31c51141e076254e68e1514d3806e81182083cc0e0407057f7b04884294214a51ffc861a236d31b6d84500866108888c1041e620f6437401bb80e0407050386039180e4a0e4f072d01cb80e6a0e76026f11ba9145e0a67051d814788dbe9cfe424c29a450a4005be05b7a1d8989020641143409b78294a29ed09108529432a30371197440d74292812615b5e82420a508a664359233f88a7445c17e3cc33110ccc36e0a50850a043b8bf1d0d228cfe06cb0682a0abc14a18d0a8a5f0298029588d18c68b2344014a1141e331b1e05a1719194e8ffe565b31aa910cc11b05a10219f919fe8681467f01a000d0406d206e301b788b0a4697430a01858174c865c45dd0199031a01e860a528ca747ff2cf0d4bd2068a4346a33f80d0a06e2036a916148d2e8616032e219900f428795451bb86f82e32329d1ffc862045dd83078174c865c45eb8339d0b723d3e8d14c63e0f55468816cb2cb68294223e8141f15820a50c60f6315918f88ccc096617b2a17191ffcc53348d8219f919fe86814342233f80d0006820342830bc08aa06d206bf01af00dbc0d9b02b6062a00af2862042f63c35829421719194e8ffe44b30cc1866363c0b6326914e52360867e467fa1a0519fc0680034101b480d4c0d47036f06af0137410bb229e379882e323ff90d14868d467f01a140d4406d504dd06af021763798431022f68183c7326121e852842e32329d181c0c0f0304904d4596c858007e3a115482dc32e20272abb540a58091e42273837829421719194ec618460781824826a0877230703f1d8a72868a4346a33f80d0a06a5036a867c90a58ba563400275113a7a14a10a640a5b02589145146c4682a0f5517660a50aebb42c0087fc8bae2cb34d83087741fbc86e807130b4c94094862a06370b3801ece847522fa81fa9167628bc0cf9214b00a5d17be171c8c6702d8815380bb885f462f70b3b15352a23c0908a9bd467f01a491a4c8d27434a81aa00d58068003410341c13ae9e0046ab8345c0d423bca176389e682942259a2e8c160043fe220f1659a87740dd115ca8b42886608d82baec0cfc8cff4340a33f80d000682036901a981a8e06de04dd862a06a148bef22deb16153874b2d9422220f65a1021ba00e6a45b55a98458c83d321e558b5686e503941145c194c8e664375037fd9d7c10051bf60e1f071381371136e84c4026281059154e9c765eca8bef22b72cc1a2ce42cee28cccf0d0d148d17467f01a080cfc0d26165b316148b0ea451134e083d96a6006e8039a9120447e69e22473321ba99d2c3d3d8ade3d3a0a5286545a9d883d9684086e80643819000ddc0702038281c301cb407350663a1e5509bc1cfe428f40d783990b4c98784812a1676d5225b2eb2da0a508e9603b501f7812cc455e4285021dc4ea2274f13ae862a1a0341e957b6c88667d5305c647ff314ec41eca3040374038dc1c9e07351659b14546c7487dc58d601e958a668c2f022a846c10cfc8cff4340a33f80d0006820369035f80d7806de02b6062a00af2862042ad452085ed44828433114cc3d2c22ed1174906b02268113808a443c20b8c8ffe5527a30bc08aa08ba434521a3519fc0685035101a941b7406d504dd0bc2531500bda031022eedbcc434990d040d17045d21150114cbcce511e2a5e785d0b8e552c0654a084286d98963c23839501cc847060652465329b5846f23ede0a50853050fb04004487a2af836d84489226d91405111c373762b904004487acaed08c00461076d22cfe089d0420190e26d759670529432a273fd10f406e443732373d1baca9cd0372837380dd00dd706fd81c340e600dfa070b81cd41cae065246532a67c14f686750527a331d19ae829e0a5085c64653a3038181e060803aa03b980b900b9703f5210f0895c44845b7282fbc0f54c4bc606488d911f8ec10802a283f790aaa0ac7435d2a3890d04053006d399f282942d310826a19f26098a14c0511e354855352349919fc0682034a8345c85bc14a546f687aa608e912290dd02fbe4443070b5087c06ee06f701c080e0a070c070f039680e6a04de05f781b910dcc8dd654e6863780dca0dce06eb837ec0e600dfa072b8a67c14f6c107606bc0dca07eb2b5a22e9120d0ea80ee6223a904757df511c623dc6f811a5c37ed1bfe86e5037501ca01ccc8fce41ec86e81659b042088562fbe45f7818d47b4e329a1374a6de0800890f429423ff9111c088f02028c5710bfc05f90ca7a365d0d00069e035301d055e128c2f04cf21480ef7c219888ae445643aa0c5716e4a44820b2304460a5085c64653a3ff9885885fe02fc82fdc8856443146070303c0c120ee607ef304d40f54b4c40cf9214b00a602a6a467f019f80d2a0d3b035286218348290b744e3a345d32d8899e43410233808ea8a3a0800890f58c3a118008c3044e5f7c859e07ef01dba0a14243d194e851205130289c0e880ec703c001ee01f0c0916065790f601eec8ffe457f8db8087f28586029422598881c43e142cf03df987c504420800852842848aac187c4859e17df2653d1b2c8d9b467f01a140d14068e034881ae00d083733445dad3d9106ec6aa0800852847ff23ded12cc0b3f17df30f8517ee194f4284836591b368cfe034281a281b0c0d8f036b01a106e6688bb462f99ab9c180f7e97df2653d1b2c8d9b467f01a140d14069103422d3ba1e88baec5f6607bc42942259865c4ba5e10cc43ce1a9d8f7e829429a71539a2451102923d6d1ef68c6e04b3011d4141e0b3b537b0b8e51c1a19080e6885dc437282f3c0e4c0acf42cc05c4829423ff985448866215e90e790e880ec7077f03dbc0f700f8603e281f210cf4415807bb213a4596c8af702c001ef1609885284efea25997ac414a11ffcc37003ec83c9c1d6c077903ed01ff01ff620c207ff309050a50c37f4296014b80a6005320c542cafc0dbc8dbf434101a140d020698165b22bdc0b0025c01f9d18ba02942b2d90b00096607e72cf0d0d14868d467f01a140d4406d504dd0cb2c7ad410010a5085c647ff219e886b6840c025d025d81cf4075c03c101e340f2041580783a13a4596c8af702c0109e83c2c14a10b8c8ca747ff30c910ba00c470312019681d5e077607d7817300cb0415807dfa13a43c802cb64200214a115ee058003f2a9a710dc88dcf44b3105b865c406e503740cf0d0e4c0dee03452345d19fc0682033f01a881adc06c90693036d8857e0c9742d003f5d4cbc0f5759f822ad9137408565f97052842e323ff986228b9e03aa03b980fa8415803ef213a4596c8af702c0067c9826a0fc7436aa46759e1c14a11ffcc2f7217d10bf4860e87ca427483ff915fe9cba741e9dfd46cb233f80d14052847ff213a412cc0afb6e2f040042051056074b41001102e41580ed50abe08d081005171cc2e5429f01508150c07480767906040f9885801d1a2b2cd17de06e8038a8acf82002243d85bc840a02230223871b905d60800890f429430b39102e0460023090b3d15b62cb6450b025985f8ebeb961b7096661bb42c41daf0528565b22bdc4e5c2f4944b3077f51b2c8cfe0345371782c02cb6978fa77f50d98c15b5eb10b3e143304858200a14a1171c8ffe420a812e00978097a073d83ae80f000f06078f01e480f28c158033d01e1152ee418103c32b6647414acb345f781ba01bfc13660a508ffe6149a12e01cf60eba03c003c181e3c079203ca305600cf42f5b60c0ad998200214a10b8c8ffe612da103009740976073d01d701dfc078203c681e401e4ec158033d03c1d84c28bef138281e1565948af7027481df1121e8ca747ff2bf2d185e04550352a1a991a9e8cfe034001a140d1406d2034b036ec0d8223bb4310211380adc0c1e048f28f85da7414a11ffc84e9196522bdc37641df28455092e080085284653a3ff9185e0620460f026e80cb89be04523816e4084c0ce7431e099e829423ff909d2424003ec83ad80ef207fc07fd81f2082ce1f860a508ffe433d02598845a415803ef03a580ed40fbf07bb01e951ffc8afb140629ec44f5a27d35d1f9dfd83eb08c7c7fe41f2a157d084e0c181382194e8ffe4351235191a8e86a4467f01a000d040d07036901a980d980dbe03102f0ecf8c414a114ae188b434b2c630697c14a11ffcc1ff03ec83ad80ef207da03fe03fec0f900f5a44e7825985d700fce50bc0cc1865c4416e19f041b482002243d0a508ffe433d0285883e4840a0223022380e9007540757c17c829423ff909d2096620f3a14f81d9e07b803ea03ebc8302cb62080085c660c59076d14fe0540076703e980fac080f02e502e69c9841719194e8ffe60b90d42917de05f813829071d0c120ee603d523f1d15fc19f2436aa1a1465c4416e0346b3b0829423ff9835e877607aba1f9515fc045506178cb8882dc41b44345233f80d4409ba0272a148080fe1ed66786b3b048d8226e93c1c1a0608008ffe4efea36591b2e86cc46cda33f80d000682034281a280d2206d206b7835f81a5c068420c8210180ec08ed74ecc22bf8167c0ab6022a8970d185e045c42b70620a0c0846c00f4cb2ca457ba7d387b783e180f8a0528450b025986a14ad374efea4608359414a11ffc84e9057f025999c0c14a11ffc84e920baa2bdc15fc3bc10e99315c51ddadc90efec3ff952f00bfb6a9d0adb778306954697233f80d04068a0340846c19e1c2bfe0a14f03134148d9643662366d19fc0682034281a281a5c06845f9506820697188ba0820f07855f40c28348a8e59cdf438ed0e3c8e3e4372837380dd00734039889bd93294190048a6865251650e3f82002243d6adc848442390239d226414a11ffc84e96577052847ff213a58ce414a11ffc84e9821305a46a732dea1535266b1623414a10a64188b4c6919f287ef2dfb46a7237db02e22171550dab4ec42dc02d686abcb5150577a15e969f40499055f8115021e0844d31770b3702cf0db95822a3f7a167e059e07eba3f7d48b4b7db821f1f5f4cd6bffd9c18091690dd0b2ce6adc8468465d0528450790205451c2bfd95dc1645c18417191e760f3e174d040042e3212e812ec0e7a03ae070ea072c16a8819303e61b9e1cff53190401432a28ded110c06e8120208c1041e621110386039181c9e090e42432817c81a004165040223b81974d6761ffc8aff206ea622d0d2c868003530bf2c3be410f0ca1c122140e8a0a1024c216d1066412210ca88cba0527a247c414e8b676f370401516e211e4e03c14a5146e115168b70a0f1df70581512f0652465328f3018dc21cf12988788829423ff91ffe0c8e033d02fe8814c8e7a039f01d701d760efe077f81e281e2e878d03c701e400f2240ab44af013a415ff01820a508ffe450b016843870e72e0b8c8ca7604d2311c0c480cb6075781dd80a508ffe427482bfe005414a10b8c8ca747ff302310ea80ee602e402e5c195c0659050b0168409d2a4ce0a508ffe450b0168409d20aff04b3010f07fe2222f0ecc34f28242211a8d30cff5c7fd03ff12026b013112bc1087437b237b90dca06e806fd8373c0e54406003b503efc0fbc0f0703e50bd9517de1dfd5803a36590d988866067f01a080d140d2e62f30ffe45fd101650eb8079002d0810f128e414a10b8c8ca76027a17400cb4077602e481958142cff027fe43ff380030f277fe1052847ff2ffe48084875c03c803c1d17f40a1602d09c83a00981da81f7e07ca2011ae6810800890f4efea19241b2c86cc46cda33f80d040685034401a280d220d2e03420622c670211b0045da22e9686a8489024d09d19109c12060a50c0154efea36590d988d9b467f01a080d0a0d2e03420622c142c11b054d50528450b395f82e32329d1ffc8bfa200121740188e062403bb016840c9486d946db26e5919fc0682021cb1a59cb4014a1142c05a11c2b21001121e84600230acc082e323ff9173c0b9f03ef22fe80b42bc020b42996270663a5a0ef207d9075b03fec0ff807e14cb28f5a84af3405829423ff90cf4077903ec83ad81ff607fc079381f85315086de434101a040d98194f086d2f30829423ff9157c38544374037b80df407020382838781c9e073508438fef47f88878d03c803c9d0cf4fdee7f283f965fd583cf9fbdc85210db292905f3d04884294a1951146e0987053dae1bd0a4a04de024c226fd137c893f1f6e2335813dea9de4fe08e0e82e322e780ea80ee60cf921b490daa8cfe0342819f80d2a068d0c45814a1142c11b016ac29700166e0fc742c0342787fd81ff1fbdc14a1194e8ffe433c019e40cf4052c0297014c00a64077903ec83ad81ff607fc195f819710dbc86820340813780a5291b003d02d16845dc12210a5286545fa4a28bc146e051c051d01261198e84a4066f0fd59375607a042002243d1d7c3f65420501118111cfb7a0a508a1604b301e604f5a27b114062ce04749427d34433078691e6eb3fb02d33b408dd5814a112cc0f5a4294228586a9a350703cc077f462b80ebe0efeafd78244214a10a528a7b5c37a28fc0a4a0664026f01261093205b51f9703d690e82076003be03d1c142c096619c081e990b00342342d30e67574943d3a080085c65f8ba2fbc62b83f24425d025d80eb80807384d090f4294225987e32077903ec843ec23141100048f246c0835ce5a07d92fb36080085c65f6e03bd87dce8a7f02a0015041d1e0ece040781728173407d94487a14a112cc0a161c6f09a49684e8b87459b82d1c0b7007ce5f7b824797dde88a70345233f989c4329d0d2c8698434001a140d8a0dbf0e1e0b278487a2479114e3138422e233f8112e069151dd04004487a14a112cc3ec91f6ea1118111c0eb653d8a3bb9f6687a0824421951130e09be44dfa24fc19ac09ef47072383d0dca0dce037201bf84d3876de4f5a27b119c08facd3e9c1001121e85284230011840ef28a1613d88fae90b400eda446f0251d08aa089747773eb85f2512e03bfb1dfd497009069d253bf684c38227c4df446c110de0867033f243c119fc08a7034401a28113c8eee0a52865447ff8fa6d19f6067c067b01dc80f1807c203f903d991f76b883198f052947ff8f9bc0ee4078c03e101fc81ecc8fbb5c2a29a710c080442037401b911bac86ee06f701c080e0a0e1e03728375c09bc0dfb07070395c41280fff1f3ba3ce9171c898704dfa18443c4c136609108fff079d2261c137cbd9d449f045094e6a69c8294a19517c9c077e076301ec80f5c07b042d409a710c08087e037221b991b9e8dd6502921b941b9c06e806eb837ec0e1a073006fd037b80e6a0e5706532421c533e0c6610aa0a7b8244214a50ca8be2b07dd03b580f080f7703cd228dc68b689870374037b80e040705070f01cd4210e04de04df229ed112e05250293022ed09308cc74345212640cc80cfe034a81a884bee872608028b8e432a216a07c3284bc04bd01e041e2c0604026ca37ed1bfe86e5037501cd01ccc3bd20ca52783437401bb80e0407050727818100884087e7bfb0401424422e390ca88514028b01d981ef484165cf42375940a486e506eb832181c1c0e5714d70689c27b4100509108b8e432a2f7a50a280a2e03b3012441e5e841644c38375940a489bf44df2375c190c0450472b9e1e8244214a50ca884de1eee22d5c0b58049203ce21705146e098702c02f5c8200a12210a52a9cd020b2231c08c80490075fa28dc130e248744dfa26f91c1e845046e7018480c2207310c6806528200a12210a528fff04130112408940ea7474ba3add1d0e8cfb02d409e0d0dd007051966074087ff8f65c1fde077203c601f080fa407fa47b32a6310dd007020382813787b423cea0e608e66437281ba80e500dff49070529451b8261c78f826fa091085295c37a29ed52b08525629b04884294a19517ae20fba07df03b580f080f9607bb81f850f60a98c467d81ba01bdc07020382838780e6a1087026f01e69146e098704df229ed0a4a0526024c2331d113e093f07db2a56178168e0f45f79b379e88a19f919fe86814880233f80d00068205f781a280da406a606970351c0dbc3c721e82bd5f9d7b87e49e9b0f5100fec079403e483db96a1086e806f701c080e0a073508438137820103d4e0f4122e2123d05294653a3ff9146e098704dfae1bd0c18066408e386208294a33ec0b503d3843c08638d1bfc86e807278d09d5b3289ba676123041e4cbccf8200a14a5171c8542054301ee80fa007da47afa33ec0b50056a4713a1c510e2a8716471721b941b9c06e803750375c0dec0e5b039a01ce80e440e1e07278d09d1ccc0700084381600518a89b756d6a9578200a2e3923603c721e828f3e50a840a8603ed21e650b50060465a1052945c7219510c140c1707fd21e790c080987051b81371366c26fe080284884294a2e3979ba84bc04bd81e04103c2977477ba638d19f605a8051b81bf91bfc8dce03740376c0e080e0f07278d09d137c98ad42c0024fc228414a50ca8bc991e69233ec19ee0cfa03fb01f241edcbc3c198f3cb542d408c10091086544302083d941e621110374091a80e040705072301c941c9e072e039a839d8684e84de02c00f2e516ae05ac170d3cb716dc07968294a28dde3f412210a52865443fb01f241edc87a05a84228dc130e1ca203740e1bd0e040705070f0137814f6b55344dfa14940c240cd6024c2abd5127e0bef14c389ef8294a29e814de04b6025a0f2400fec07c91e3a07a08244219510b503c79456d88c1041ec86e8038101c141cb43c81428b028b81976920a210e84de03ce2d54d130e089704dfa1831c1bcf10c78e6858019fda1f883944421e0c08f1a6080284884463811900ef48ebf43020261c530e921e171cbc6542ec01765e234100578863c5d1e2b23c58103c04100d77a9778200a2e390a840a8603e8015a534c6421e78a0108743fb21f890b50314c769506f646f721b940dd00e27039801ca8788e38541edd05a843cb07e45d7ba16a07fd41d980f0207ba07bd21f250b0005a8777335090e6b05c647ff230b8201e862045ed02eec5d341ac91ace8cfe0341019f81a4c11b06a9106b253ffa9a68294211d40a4011b3120d0ffe457fb2ba860fa2efccd4c43ec240205284653a3ff953b83acc031121885206e06151e09a40ec0cd0312209570a668653a19715dc8854e1ffe0fc65ded8f0183fd4f01c7ff414a11ffc8afe04b3331d857f30d287ff23ffc73409dfd46cb21b311b368cfe034101a140d140d2e03420622c15f628010f53052844b33a3e85c72a77815ae8ad644dba2a794efc4805167c0695467f01b640c9c864d431c018e8eb6c2cf8236021c25451aaaa4d03c2e390ca88645032229aa9c2c840d8294aef444db60a1f18a6014a51ffe06041398bb4a8d0f0ca6839a21cd50dca06e807138373c0e54a2da0800890f42348233c081a891e44cb86bcd13bc135a77743bbe7681053a6a7d074503b201ee473cceee61dfeed02091085284294a3ff9767c3b404497814400f880f8e1dc2233bc14ec053c067d81f25744c9dfd45f7836591b2e86cc46cda33f80d000682034281a280d4c0d2e06a381a10240211b01d2501ef90a9c0ad74713a38b90dca0dd7037201ca00e00300704dba3d190f5c84c813e9a14800c3840aa0a508ffe5db281f250cf43a264efea2fbc0d988d9b434101a141a5c06bc0342048040ad8052948d80e9280f7c85b102a709c4d15ae8a77038aa9fcd0dd005b809b8b4238294214a50c080a1f18a609c510dd00e4f1da5229dc0b88b42342dc02598769891b0467fa1a050d00068206bf01af00ad80ffe457d903387ff22bed3c8cebfd1c4e8716471721b940dd40dd70394039980e0083727668bb360a5305284294a1418142c0a0f1d982ecd476688a774ffb06040f933b3213d527eb8294a14f13fec14a5761a3b2a13e221fd919f69eaa080284884294a1951125e0927065f01f250f5c8cfb18a609c510dd00725072781711762c0ad7456b22a7dcf4c2e391c4e8716437281ba80e500e660653299c4329414a514f40a7713fea1f250f5cb14c1d7fa389d1c5c86e506eb81ca00e00c01e0802b9e8456ba2b590dca0a9f06fd89eac20b414a10a528b8e432a23ffc0c0a060a060b01988198c0755077381e381f0e0fa707fb817540cbc0fef54088eb4512bc0a7a029d029dc210ea81f437b21ba00dca07190ef283f5975a88a1650273ad245f7a8099d1f28138e7b8eae875783a3b1d640fd683592a7506b3c3ff915f6cafa0a50bac4430202599d54414a11ffc8ffa433d028580b4039d90900ba3e8294233bdccfc2fbc75623ab61fad0b3b43ab05284294a259875588a167555054e0ef2a2b5d0e348dce0e2905295d2503fe919f63aa4754b0ffe457db4069d4d3a9c87ff21b911b9e86e503740389c15f63a6515ad04015d3e84168200a14a5153e0ad74713a1c510e2a8716471721b941b9c06e803750375c1cbc0e0f038d09c601ccc070002bb2194908420420032321371136c8a6e028004f5824423ff974c88e27438aa1c590dca06e8037501bb01c8e0e5e072789c601ccc05c4432922df915f6064644ad012b009a0043242aa3a4e8200a14a51ffc8ad642aa010c00ab80431057d8e9390dd00dfe03850397c0e64280944db21949194c853403232279c5034393c0b888f5642dc33f082d0077f51b2c8d9b467f01a140d22068408d80121508d4ac0e436e366e0a508ffe433d39b282d8b1638294a170914f417060e4c86e50372269c829423ff9746084e972d105295d13212e01d760eff03c10e6ec73669fae112e0afb117705295d0a214400e88076503c001ee0742ea6d1453d0a07d0dd00dcf038a81ca9760c14a10a528a1673693a0c43a403b3c0fa80faf029423ff909d2e6820a508a160294a1719194eb9f5432d03abc0eec0eef03c903e380b92065610a421b6519fc06951cda214a11ffc88660274afc09cf221d140ec807c473e139ee080105285cf3399f859f0ab2c528a21c248d8384798aa0416837201ca1355c14a148ee3ffa0a508ffe42748e7751cf60eba078f39a09ce50e731117e0774734505c6434aa34b919fc0682036901b640d98064d4327231683afa29b1174d3557736b396f72bf08660294ae7190ee8e6ea0800890f47ff2e6f108c00461057d8bf1d0d22b1a81a4d39a20294a9b4514f4281f43740373d34e414a56a9c8a774fdf05a01cd7aa5148d841680528abee20b62054e0aeb0654472781cd46256452e166e2acb14a28e5b512cc14a21cee0ebb0294225983174c1ea166e05a605a38ab2c528a3996473bb96d82002243d0a5085295cb6a1118111c088f073d81d140e90074e474fae5bc5294b87f436ca36d90a741087467f01a080dec8dee43528345c0dca06e8045b237ec0e5408661c2a0a7781d0c89b743a0a13200a40404a0a528a7772c9040050e1246c05f7038473be30ffe457da16987ff22bed3354d55c0a5089660e150e145c3dc10050910852844b30e52d118e0465073b83aec0ed0336054a2846c05f70385615c482bdc1db68ed65457076c82002171970fe853e053f029fc0a80054102e903a3c1e0c04040407817281734385c455f0e31471ee0f5e5c97814a50a183854437401cd4201038de596d05294653a77fd168e07ce4e250276c142e3900032e236e91b7686de467f01a000d04069106af01ac80db2069e06ad01aa80c9a864e4ed88e44830ce099f39b304884294214a510cc35084374037b81c3c0735080401e61146e0a7b451f8149414cc8498424c8a368487a3ff918ae064e436d21a001b0e28f21c2d891e827c0e36d71be88661c7683e5d5d7085a605a38e1483e74243d0a508ffe457f030784182a69b0e6e81889089c06d4448f2341c0a42735230ce3d1e15ee05804d250af7596d090f4653a19711b748dbf467f01a140d2206d9034c0193936b607ce45a38e3280908944e255f0ffe44330bae01f2e8afe429f05284653a3ff90caa38a11c52218e40a44064d436ca36d90db8a0bb467f01a080d0a069506dd0369c0d2838a84433021dc5d700f97457f0a124206e1d8c3655090f499c21211126c4abe0a528f5e428638898487a329d1ffc9dff45a381f390c7021760e25019350db286da467f01a000d880d87036881659164e88e6033902479187ca654183f388144330cb295d700af74d251008439aa1ba1c2a43ff915f69b2a70e2387c5c1c8e968e41810015596294517df2870923602fb81c2b075dc708e1f721ffcb85d70d90529432a2824dc2a414a570a284b803c10757d0a6c0a76067b840210e6a87365c2101ba00dd4072a708b0afb62b9231f433f0afb380904523b97090f424481145aa543ff915febbb61b9e269c600d26a01ebd040057df2ab2c528a21c242d302d1c23602fb807e7a11d0569a10364d381c6b54ef21ba8294a19510dc88dcf437281ba00e1a073508041c0687ff22bfd8ae43ff908aa0c2f1886862087ff2c57117f43ada0800890f5beda205c117e04600230812300ec80ee603bb01da96fda3813439421ca50e5486e506e701ba01c3e0e3b0398039bc0e24072006f701cd46ba6dfee0a50852948310d4e46ffe89ce04eb01d816ff886e804b3010f06fde8b3f076d2c6790b620adb05c3216e13c8cdfe50e6a86e8122d03b69167edfbe0910a3cc5bf321cc51b9c071e039c0dfbd167e376f1db52fbe4cd69f5f83932393d0dca06e8039401cd00e648f321ffc861a1a7f08f310e648e66437401ba81c6e0dff1bd10b068200a12216ada86e806f701c301c3c0e37072781cb80e6a0739073b0d9890e608731473321b941b9c06ea037201bf00e50072c070781c781bfe371645f78d5ac6f74851003a2b7138487a329d6f548512051383dbc1f0c07c507bb2653d1b2e86800353014a11ffc84e95d2f052847ff2dcc46e7c378103e501f7809d2de8639fe920e0a508ffe430d0116412cc379a160d0cda42c90adb1bca07a582e322e9917fca6051b2d04551bc8221986ccc788a121e865447ff89e45117485b8034522e1919fc32c945b381b2409120cc7466f05bc829421719194e8ffe45fb8dd650ba00c4703128196809d20528422c810f012cc2114456d8dd9c7abc16c46cca0b8645bd89bc909308ae7046f20b193c8ad1c908aa05b802b002afc6e668b86468b22d680b62068007eba361c2c4414a10b8c8ca747ff213a46e888b9e03040182408780966029421ea96988266a422a867c90ac0052c02980a47d535410010b8c843c18c3a29fc0a809a3e0800890f4205022380ea80eaf074b2653d1b2c8cfe0345014a16be83ffa0800890f4294a273809d41b395b91a1028111c07540757845d5329e91820d15306b0200214a10b8cb719453f815001e8e843c04b3266a879d865903caccaf045d4c5706e20851003dc83e386b0c3dde0a508ffe5b86013a5b83c1d940ed0077407778d5e076b414a50b8cb6f742e803efd5f7c9062059f83f5d6df29cff04eb0788967883cfa633ca4141e7d040042e32dbc114fe054003e5210f1347cbef96d8c90621b722daf46dce87de43d5244008ee4d9ad5afc47726ac61f7a5cd036df1b700d699b1d410f07bb4100509108b8e432a23ff90c34319e42d88d994170c8b7b05bd09bc909308cc7430802b9c0bb8a45c42c7218640c84046e05970786c5f7412210ca8b6b81b5023dd920c40b3f07bdada6d0a5289d60e7f8788967883cba0a50852942e32329d181e060903ef2c69120c406d25ab1a33f80d4a36a244eb073fc40eab00703d5213201ece8520138f0f3b520a319e8244219516d22315a5ad32c6790b620b8645bd82de84de484984663a2b9c11bc91726cd685295b440275839fe1e2248310cf10167e3cde0910b680132922dec0930852944eb073fd199c10050a528654465d0190016f40b8658d0a2d98149c290f4677210380a528b8e44eb073fc40ea9062180382f9c4d3414a539fe09d60f112418867881e6a0ca885b103191c11832a2d6006c6c0f77074b01f281f7e07de07bb08f310e508729472b21b941b9c06ea070f838ec0e240720071d0d74c0b0836390663a14a10a52865447ff213a46c748bef032923299190e0cd7033602e1916f61b39451f2e536abf0640032921801ad1c10010b8c86545b00a29f814fe054002a083a3c1ede07b907d301f58101e05ca05cd08f310e5087294372837381c3e0e3b038901c806ba60f9a459f8d83c198e864005bd019490ca28b8645f7818a816b424c6158d0664029423ff909d2043c04b302b1d4d2486b845b3833f8170c86be06dd260882002243d0a508ffe5af9a22380ea80eaf18ae2653d1b2c8cfe0345013a48bac14a16b82851007c301f14479887284394a1b941b9c0e1f071d81c480e4035d307bda2cfc5f7c8bef0ca7a19491b2c8d9b4643833f80d0a0f5b434501a440d080a0f08ee35438200a19516b860cc75329218c80b6426f6537921945180c0b2f02c722c7d15ce0422154d06401035b59b832a2d63517de1062430001ca10e5286e506e7038ec0e2407201ac9011646b0c2fbe5ad32d66c198ea71c13292c6790b640651459789bc915ce163a0a508ffe5ab1b56f8200a190016f4059942cd210c055dc1221659012620c800b7a0328a2e196342858c104e2166511ec2aee0a508ffe4274810f012ccc46a0ca886524653219006b0e8f8e42b93581429423ff90f8804e90cb28f4690ae06548244212501cee076503b401dd01dde35761dad05285ab78ffe829423ff96ae48bef6adf065443292ba60653413a58aecd5946cdc1ca80e64d5a6118e046449110b8e4831019494cde329a0d0a232b51470b3f0fd505294e7f8275906e41da98ad412210e688e6e43728375c0e4c06f82fab18ba62b927b20c5d269283a0214a509d40987051b8a194e35cc2517df414a10cfc9c7b19ff089e116d189a684304004294225984384a366090b052847ff213a412ccb4ee08ea6d1a4e2886e8503f3539210f060416c3a69c837b237b90df086e503740375c0e60072a073723838200a14a50e508729439521b941b9c06e8071381c980e600df7038901cd4518a8ca6537b0c6854ca48b864527031fc0b1a056a42af210c010bc12ba0d7c8d7e467f01a000d140cff5ab3065442d88170516f43428198f31185f7d06e806e7b00682942365938f6365e0cfc8684467f01a140db20d9b43b906e446eb21b941bae905e155c08a608baa4dac2bc41001081a846c04270482829423ff90cf40bfa16e00a3f97c8414a10b8c8ca747ff2d2ed0b9c0605078f01f100fa80fe602e402e5c195c065907e3ad35c0ff88a1605fd01685499c14a10a528cfb0f108d1a40fd48b3f03d52d31033e4852c02980a9a919fc067e034a86905216e846a22f306d2436aa33f80d0a067e034a81a3485bc1001109e6ae20a5285c64653ad0ed188e06240312818980f240f8e07d781fd01fee05c9032b019600fcab44107fda33ec39ee346907eba2cfc694007b55835b48c8200214a11ffe0a0f14df8a9a9523a29140d2c8a6f519fc040d4290835dc0d7c06c902de0c784114c0aae0af1052945c72d1d90a6a0a6f025b0421d2c1e06f646f721b940dd006f006e781ca85318b43108310d15d437e04d10d1389ef9a3783f7d0aaa0f57422a899a94f1c45d60b4827184643887fc0dd0106262510b4e12960d085210e06e810ffa8988294a2e390ca88a67051d068c9a2cc17710c68b38a686614a6112ecb320e54298c4200a2e391bb40dfe038501365107e098e022221771190ca5d60a5086f852960375c1fae8e6e11bf8873c1fbe87b54507a91d829423ff90cf40a1605fd0bb890a44d011315086de434101b30329ebd260800b42c121f0a3704c3a5639356040192961087826ca44fd40fc40a46fdc2479113c84a6020d2fc7831b3129824421951503e340759670f4603d40a07d3e34d04460f48bef032921cc11ccc86e5037501ca01bfe34050294ad04909d4cfee6806b65e663a8bef032921cc11ccc86e5037501b900e500dff67cd0b570b8b32ee0a51043c18c3b07a8cb28c1e917de04dc59fdacf111f7c85800fc90f3642c0079a8294a29dc0b8885b8027501e5536728ad642aa03ff908aa0c2f057b21af91afc8cfe034001a2819fea002677e33d94294a13a80f2ab3c3434521a3519fc0685035101b541374cb2e0802852844dba1371099033cb43cf21310082cb2e2026801ed11eac85204527052858038ce956788079642900cb89149cbe0c5c7422ed1174844e0226a79388d8219f919fe8681467f01a000d04068a036901a981a5c0d47036f026e86746cebe673c243e194e8ffe44dba1371099033a64df001971183c6ae61eac0b8e57c187958487a14a5137404ea03caa11545daa110d4777052945c721951189c0c4f0314832fc0cc03382596e01f99660c338119b601ff919f61e284398239990dca06ea0372037fc65f284ea1e7f337f1e7f331b0efeb31d8200214a1664e07e64c6a0cdb50a58052e0298062a1657e06de46dfa1a080d0a0681034c046c1791ccd010a508b3719af01ff9142c33604efea36591b368cfe0342886d95354a5142360bd920a528cfb02d402d380b4807e043f621fc108782c46429422fbc329e865046cb2366d347a87304398a33f80d0a0a0f0372837380d22068403db21b900e120e0f530d32db583d214a117de331203ff228583bfa8d9646cdaa02519fc0685037401a280d080718071b046c01176aa6a444b816800fd8854e22f1052958ce0cc180fc0b31b198ea77f40ffc85a80275331291fe846c16cac36590d988d9b467f01a080d0a068a069701a1197d410050a528cfb0328a18100e608e66437281ba80dc80dff038b31538294214b00a5c05300c542cafc0dbc8dbf434101a140d02069808d825c0996e01f991e7eb2e21978262a10dbca5e94341312f982622fbd976421dc0a149dea080289b7426e2132009880416426801ed90f5884555f9306a54353233f80d00068a067fb03182c001f8162ba843c630f040145c721508150c07d003ea81f315eb23e5a0ad48e2e46eb81c01242428dcc4dccb0c7ff49e5565b4cb1c487c293d19f41a540d4406a518d4891e822a830bc3b968c1e0c411ab60a512f4956bf1b14822a316b98beb15d87ff83fb80ff007710cb287a9820021719194eb24d45f78c8e06480b1b019142c9e9181c0c0f0304018240fd4a11a03d521514651610da194a233f80d2a3188468b2345d0d00068206bd81ae80ae48ac7422699cc834501ae01af4106b0563a15c94c120558022690f08487a14a10cfc8cff4340a33f80d00068206bd01b480d4c0d2e1304867c9123c852c045384e58487a1719194eb19c4623818900c4a0fd747aba84800a8a325c433f233fd0d028cfe034001a080d140d860362834b80b10988b02d7096e920da856102cb2253c593c14a564ac10b7434aa33f81b0cc94a0a528d1643400361c162c8466079f2243909d483961ffe3247192203fb80ff0118d0f530fe603fa046343d44bef94262b1b0509d106287ff82fbc647031b0191a83fb80ff019640f530fe603fa065903d44c8a16458322d434221a141b36194f43fa3225886d322b87f332259912ac7d00fe8653e1e9e8fdf07ef196482e32329d0aaa31ee086d0c7d06430860803d52970d4cd48d7e4cda188b8294a1719194e8ffe4ca7a18900c4a07e547aba8480185e04551904214d009d431de63b9052851bda90100dd00486448721c941c9e0470139601659411606c5436321ed50d0006820290035181a9c43321b2c86cc467f01a080d140d2e62f90cff4340a1a110d0006820342835f80d780d9b18f08970c0f540f57329f05c64653a18202b641b154688c6da0802848845c7219510b2c8b274238016e0090c8de646f3a1bd10dea86e5037401ba81bae0dde037b037d80e5007340727837fc1cce0b864653219490b680b67024c2331d095c8c7f022c21771085c05e8136d06c44362a33f80d00068a034b31ad90a6884e846328e0e216e1e561ffc861a45190555158f09ba5dab0cfe03410369d6a3419f989741719194ea7d61ffd048846f70393d8acc3ff90c34912a6276994f46cb21b311b368cfe034101a140d140d2e03423188831a8ca68296062a11b768dbe43400341c0d4c06a4219910da5709194f46cb21b311b368cfe034101a140d140d2e0342317c98bc194f8c45b16d82c006314567c9f4c3d2c36590d988d9b467f01a080d0a068a069701a10311610da045d28574114c9d1a171c86544627018a00fc0a6dd42c0315585c7219510c140c1607df2160145acbd697a4c1d501d5e8f5a1eecbd2630e22e1a1bdc0e4f039aa86d9459071e82ae0b7e856ba2b59136e84dc42188211820b424fc24c42e390dc88dd6502921b941bae0e27072b8877415ae8ad6454f017d02ee43ffc1f7687e945a307ee978fa8ff486d433f8d6bc1719194e8d3b06dd01b883b66865c44cf217c109641a048d8434b83116bb3a624e171a0b888b67313306103e7907320ca5067e4f7e26ab119fc0bde349d05c6469fa1a8119fc068206cb0369c30fa2e9a1eae90ee2111052947ff2c25061fc877607fda33ec5d7607e542be0a6e9883c1b490daa8cfe034281a540d1a853a0a508ffe44b30c4010cfc8cfe0369217f87ff246c1708c14a10a5285c64653a3ff961cc8c0e0607832dc1dcc07fc467d8baec1f8e857c030f21b490daa8cfe0342819f80d2a068d1431b0418294ac3411d8e07c8467d8baec0f78afb31249304c82002c35c487c1001121e8af717a4a118008c20ed74240a469146348ff43628bc7e1ffcb09f175c0c32d86543ff915fcc3060a50852947ff23f39143e2730165b213a415eec12e15b605284294a3ff96148877943b02287c0c0809cf146321b4919fc06a2035288a6c41eca0f3118208444596c86e8072301c940e5c0735073b0c0085b701d8a0a50b0951ffd0529450f814307b7414a10a528ffe453b033ec4f2a8779057b816001f9c84e9607f11a104d38c1dc0910b0874374037b81c9e07350804088840b88a707438b040145c72373c0e2a072a14ef0a05c15ac8ad750e2a15400aa29a8612cc23b016bf046c17a2c2bdc0b002ffb1834ac1a860dc0fc7076b81f957b2cbc0c60d6229b607f2c860a5324bd0a530ca7581f0c12d60c68cb70773304a8487a3ff9606086e446eb21b941bae0dfb072b8c131091a28c654ef01b4919fc06a20352873dc136e84c803b0230bc08aa999e5f8cc0b21f8ebff6607e987d436921b5519fc0685033f01a540d1a188b17342d5997e32fd78653a32d80eec214843f2a1b651b6c8cfe0341019f80d2a0d170c45846c16accbff55f8c30294763814a112cc11b05ea9040042e32329d1ffca8c6533301b4919fc0d3b035101a940d921cf717eba1018167c05a0076d21d81185e3002022a81d89600c89ba03740772d5e128dee072781954133ca65e02f88af6919804dc86ff01ca838d6a9de4661052847ff230bc08aa052021990ed703de2f658294a29d80a781008439a21cd50e6c86e5037401ba81bf60dcf03950bf585fd0218417f483b5d7b2cbf197f342e395fb23cba0800890f57eba8f0c08c204620e35aa778136e87604264086fc37d21d8a38d6a9de5f0711b05e9305c64653a182430fa86d254ef033f8136e86a503d52132008aabc263628ae121ffc8c2f408f22d20a51067e4342233f80d0a06d206cdae6a8c4582bed771414a51ffcaf5e4677833ec15f6beca0800a8b10206aac0d561c15f07e7461d87ff41719194eaf9d4623818900cb40cb603bb017240cac0ffb432521b6519fc067e034a814a11ffc84e90c45846c177141001121e852847ff2be0508c00461024683b980ef284e902942259965f414a11ffc8a1604b309a615ee22f074990018850c448cfe125283658f6641310098a85960a5085c64653a3ff95edc8c0e0607832dc0ff8861e4369233f80cfc069502748622c0a508a1608d82d58829423ff909d2052857b2a1f2112cc0a16175ead379729af49829422858528a2a6a56ac033f96a34116411f4bb1208a026fa3c1ab2ce5afc436a0b009eee1b2c9a9c467f02298e3acbd3519fc068a0369022e95cd488a63539067e06cb0b56526aab9aa1ffcaf3011d80b618080085c647ff222e9114c045413a30bccd19fc06d20310a78b10c280dbf45d321a14481a06985e410400433f01a55790410010a508ffe433c814c83150a0ed06dd236fd19fc0685034501a60117488a6022a0ad44206c14a147fa2f144299062a11b748dbf467f01a140d1406984b810ca747ff2b65531168695434c28c2c19fc06850369036fcf11c3ff9185e13920d1406b805672bb442b3414a509d43cee0cf41f860b8c8ca747ff23038181e0ee6061fa1b491b4e86d54dc7a33f80d040685021c81a540d74068d0f8a8ace829423ff90cf47b1e0a50851a232b089f0294a16d01476251e0dbc8682470d0ffe436ca1b691b6c8cfe034001a080cfc069503688345c1b4e25c021a9052847ff230bc148c1396080088bb55c508ba82002345c1a5c08ba44530103542baad46080088bb53ec08ba8e7baeb78653a80d175f41e001eeca6ab0f79063c0cb906b253ffad449382a160043fe87760b009fae0800890f569a22bdc5ca488661752a118008c204620463012341d740ecf077301dd8100c0406458d090f42942329d1ffcae68174a21448144e04e908d8233fd0d0006a65d2f064042b907a24c7601154272c14a11ffc84e9029421719194eae604312018980b98087708d8210f010ce067e467fa1a051f7e8cfe034001a080b00068a036901a780d4c0d5a069701f955cd6852c02980b9c8133cb87e34e089fa4267211c808aa106d422723bb90bf8ffe82e32781c7ff414a10b8c8ca747ff23038181e04e9149011b0829423ff909d2b94e121e85284653a3ff914cc85210291024790cb88b5f42d72d7e2361052847ff213a40800890f57202118008c2048d077301dd8451a223603b5288c90b000d2651dd0ed78200214a10b8c8ca757050b7c1196c05cc04b30b8710a5805301535233f80cfc0695069d81a945ae80fbf42c001f9554bc2bbf0242a12115c4207b542390239c53ba41b609f02e1e11498f578200210a44cf4b8590cfc8cfe0345022e908aa3d5e1ffcae0d07dfa16000fcaad594346a1a140daa85fe1eae9220422a919f829421719194e8ffe46070303c0c120cb705cb830fd12cc06d2436aa33f80d0a067e034a834ec0d4a068d16ac297000a6029b716cba7c549a9414a15bc887b804b30b7a10a6018a849412a6a96ca81f310b002c461f2d052856bb2297c0a6005284294a2858141e2d9c43c001f211eb6a9cd16e4216000c082783534e01ba01bdc0e1e072301c940e5c0735073b03cb909d4b6e21ffc8f7656e00b6150d74868206d3863b0310c3ff90cfc8684467f01a140d7006d206cda0cd8244214a55b5a28c04292814980930a2d145bf28d28190ea3160a528b8e432a23ff90c340a67051d014704d228cc745bf868e10c820cee47332186117ce839e588c2d951527ad9783c2216003c341e950b001e9a194e8ffe51fe8b62519fc068a0369097010c44869851858307892641a541b74a9c653ac814a4fc6622e0b8ca4111203815991176855608c1868a833f21a050d089efc467f01a080d0a06d23e0d052844b32d6382002b5b11a2e8682035d02b3951241325081b0400445da22e9482288a606bb210351a0e041a5377090f4653ab5490a240a2703d1263b008aa08ba4c9c84e5925e040086d3a1b550d040685069301a3569dc243d54d48cfe034a836e831502d46436aa50d40d0a091e434698df87ff29f68310c1ac91ace86b4467f01a081a0e067e069301a300908ad0f090b0f7652d287bc8487a329d0a246c6e54382d3059b1072a039922228487a14a1194e8ffe428881448144c0ec703dc03e180f8a0916048b813a412cc2d0b03e4219e8142c0a6643592359d0d688cfe03410341c0cfc0d260346046c0438484854c5d01001117688ba420d172e87ff2b3901eec8aff021e0a3f80f78a1ff13e321ba00e64052845c7241884dbe0ca6432923ded18dc2cf54507899c47adc67b40f448400567503d6d537a88e70206a19f919fc068a21110b8e464383218334685dc45dd24d38294a92f565b41005107ca65e08028b8e46430321c0bb88bcf0567a216c2af41001121e852847ff2b2ed08c004610231023181d9e0ee603bb02018080c228d027482598597c0779566001da934f0269c0c5d22b287ff22bfd245c14a1142c2acb120d0528560d2297814be053059532cb343740373d5ce438781c9e114b42e2212210a52865452f42457d0cec70820a5085c64653a2858141e2c3f1642a18941f5e0ffb43daaa87855600fd7564403efd592c86e803952c6286f70393c0e6a114b53e30171150da0b5a03f2a16e01fbea9c142a284bd547e414a554da84ea1e7d040145c72b1ed0a840a8603ea01f69588c0f965516a77b963601ff0588c07e15639a1ba04f8c2af51eb50dcf038a81ca84d3826ab13272abd5517c3ff958ccab9b155801f7915fe83ea588c2a1e16258b1843d841cc96164b16820c42c4106f7038780e4a0e4f58a107284394a1ca90dca0dce037401c340e4c072406f701cd40b88a86d0d9c8a7543cd49a7054daa71443740a8a1517c3ff915fe23a20ccda41a14aa41ba00e64b0ae10cc08ff08d8210f00cfc8cff4340a1a1119fc0680034101a140da406c5036f0366c30fa2c260c5d2c278831032990ca48634063318d08f168ffe82e32329d0c48062507d783fed1f7e86040d8309c3815aca1791fbf052842e32329d1ffcabb64623818900c4a065a07d7817240cac04e904b30afd110cc11b0421e019f919fe8fbf467f01a000db206c5032603fed4e2886040d8309c380dd00ad647efa393c0aa80b2742dc05c48c5d0a9a919fc067e034a81b1057c60ffb4f0ba19310db48db6434001a080da20d1712e00c1f950f0af541f7ea69c030206c184fd60ad6538701f950aa80fdf552f0a6f82cb410015790040d55e701f9548e62ab01faf21ff13e321ba00e6426df14c70fd78487a4c94232891ad4567212980d74891e43411e4b87ff22bf854d48cfe033f01a5454bc25c04d1ca5b6829421719194e8ffe55c1a3038181e07d4027482598572a2ba915d107de87ff22bfc187e8da74dc7a1a08264a6e720a508ffe55cd81ff10cf418670f55269c4c9d2a1e1536a6c184d382202551c87aa87ff221982360843c033f21f7919fc27eb036903f1d15fc30fe106e90de1ffc8afe140c09a6c31d4188b4b81052847ff2ad6110cc04e9021e046c110de08670340a1a080dbc18a814a28adb954688715437409f18317423fd0f992b6555b4a1ba04e281b3941ed27c60c5d050a447fa1e9a0fc2a7eb07e7285e11fec10051b9e0dfe038a81ca84768041654ef0a3084db4468455562b29429422598569a2a4f1eb5090f47ff2247915f641a20800890f429423ff90cf42acb1431012150908841a04670acad19fc069506cb02479094c08b6468b2345d0d18868d434001a081a0e068506af836d80d6806d50327219353b5c9d7d146d0ffe457daa6a8200214a11ffcab1743ed225985606067a0c338a514559628620206a12150908aac302388239d572414a11ffc896615818ac450cf4ac42549eabce080098a8546a036e90dbc87f1467f01a083ae4069103408ab452e5c121208008d9643662366d51468cfe034101a140d140691069701a100908aaee081b217815138fce82002ab34081aaaeb55658f5a8487a11c45552247a090a848442388239c1eb4a86215618ab7d19fc068a03470aaa42364243d0a508ca7434a81ac0123c89361554a345d0d1886820683836d80d6871020d142a6a48ba8ab310bc4a5147ad49f243f0c1a450d289dab067f01a140db8064e4ed29d9082e32aaf90d289dab0342a8fd8487a1719090a84844234011c4123c8695467f01b64268c064d45d322f6c8fec88850c6a06e8039501cc883ec14a112ccaa920800890f424d023382e5c22da08028b8e47ff2a958551c8542054302bec54d48cfe033f01a541b7418a8153881f314f8c86e8038a89dec1f2c9b3855032a4f07ff2a87854da0afb1535233f80cfc069506dd062a054e22a7f4f4e288bd22c42e391f6ca1ff13e3241880dd007320329232990c6805dc42fa8a7dd130e1e6a194e8ffe52e028e90c75412214d3823af4c9d04004487a1a280d2208bb445d212150908849a020d02138094c43c20d228d26467f01a080d2a0d174b810634063323759522aa8bd0a529b380c698a9294da0a92e1ffc8afb022a8462845d49a70d9cc14a509d42a1e134e0a091511414a51ffcaa2f4d9c0a8e009d42a22457f0a0910f981b06110121ba151449f190dd007151514a1005171c85420543015a07cb414a509d41e560c080e27438aa6b0c38b48808d9cc9f19512c43ec231496ea0a5284ea0c5d0440021f6118a12e00f3686eb26b3cd35c10050a508b8e47ff212f012f40eba03c003c780f24081e0208013a453ea2a0015050a27553de6b460a508ffe421e0a81135a2067a0f29043c08d826b44528a1e5210cc29fb544ea181053eca7de0f08844454a629f546ed46b1826cc9c98294c14a552eea9ef03c221810358c9c9e36703bea15ae8ad654f4a21180bd29a860802a9e5026d210c420b42e3953bc0ad7456b213690aa405f60bb920ae171d08ce081b06d246d3a33f80d040d9603501a15832126e9922b915f867f01a080cfc0d96035008760d0ac16053e341b911b9e8dd6437281ba01bae0730039a8395c20c40ca650e7865287ff215f92144a450d30c913c242c12114a5a27ea1a4e12160a508ffe44e78f578294229580a140a0f04e3a621c4cf477748fec14a51ffe825208028b8e44c7013193e2c331d0bb885b6031b189083592359d19fc0682033f01a541a4c918a171c86544329232990cd821cf0663aa659319420fc4f7c2e39174e05e804d304d98244214a5096a09670931245848d3289286e7837f80e54207550df9e22924984dc82002100552fa0416442381340081a8504423523368200220b851e0040d423a2232828505288294228583ca410050858085a0a0b0529432a2a58152d20a0743208331d1474160f344d0529432a2299c0a4c05250663a11f118cc18c70de30529428222819193c0c9f053381365492613da523c14a60a0229ee139e1d863c501ffa080085c647ff22be83e0828dc120608f802b3439ec51fc1e1a194e864e4326a877118ae861e528205c6434224a60cfb417190cfc8684467f01a140da406d906cd819350c9c9d7d05df9274835324928c54414a11ffc867a10f8061f50da48da646d3a33f80d000682033f036bc1b5c0d2606db047700c9a98750c9d24d4187f0cfe26790a3a4225040054478a450081a847402ac016590d88a8d90d8b046a02a402c594644932a1b0d04014244214a50ca886e4037b037d80e682902020b21261198e88f621e304014f0e8488839324bc072742b6d44ac1b708d1c10010d7086b9467f01a000cfc0d870206a11a80a90162608d00b5e0b130466026309ee8487a12210a528a67029281261093205b4048f2251d11cc0466120d06b846bb233f81a0e06950693a82087ff22be83e08a24a19fc0680034881a59410463246f7414a10a6418a846dd21b791b7e8cfe034101a140d22068108bf21a61433419044d34a2f47ff414a50c080a1f0ca5043115ad07280bb928b40a5312014b6d22211fb5057c472f06d246d3a33f80d0406950693282090eea6a794599de5850fa0f4838d243282e2c11a8267028a3515305b102d301538163c92ea229705c643272316818ae0ba64eee932886cb21b3119fc06820348834b8993414a11ffc8794477d219e8c33c1cc936fc87fc20c48d921ffc857e4b470669162f0ffe457d02ab82b3419f90d028cfe034101a441a5ca0820800890f47ff230f943e006d246d3a33f80d04067e034a83499437c1001121e85284299062a11b7486de46dfa33f80d040685034881a040d300485543504848244219510b48764e08d4046825190cee4268861892278484923289be904c8ef784e787aa8653aa1484e78064e4eb2018b00cb89dba436f236fd19fc0682034281a440d02069848c50528436ca1b7139008cfe03428257c0cfc06943bd5090f42942329d0db286da46db21b7119fc0680034101a140d2a06a8035601b841ace069409008a0b40cb88522031c829990a30091e423902419463a27ea121e852847ff218b00a320c1e033522d7d04b415f03a643ff915fe0afe1f6d15a909cb120143cd0488432a237b81c9e108745ab816b02e0c91e07ff41005171c8ad7510c0ad687fd21811404c14a11ffc89ce04e783d593fec4400231410fb5003040146e7837f80e2a09b7456b22b5d086282ce23609f4e236022ea19fc067e236104884294a19514fde8b5702d609fcc4f5485c2453b27cb8294a29e80a7427cb0b83052953f5a14e84f68421e0a528b8e53d929f1114ec06010603a20088808714834aa34b90d308cfe034101a140da406cc06df9e2d86cb036e8f16420d8109e1036181c69e60dd09f1a0b009f2a121e88ba483581148123ca7460834077f4a14c993c727c9b404f8c86e8038aa77c839aa7b5918904169382a9b4020108734439aa1b940dd00e27039526a782b42389d0e2a86e5037401cd0201099ba0deca7201bdd26d04f35068a48c5233f81b2c77f61a5ca79421f70431136f0488432a22d5c0b580f1607f381fd40fc48b8642c001c991c9e86e5037401b900e509e5a4f2a266e50ff81ba00e2a9aae4e4814a6236877f608a808a621e1045509b8a22e90ad8a4850d150b8e4c4c21cc10dca07110394015780bb88a9e159f0b8e439501cc84094a1dd06430689c65341ca9355c1810567c10010b8c8ffe53a889d3c117688ba53ae81150114c27460d0509d950c281e2c45d326ab01b4e840d434101a80c3bc10011ffc86214f7e0369d081a8682041b1d9486dd236ed0dbc8cfe034001a080d380d3f034f01a040d981a0a4b6f068a51cb2391845d2243d20d6045213a306828343614294834091e82002243d0d988d9b434101a141a5c0684048f241a0206c36590d988d9b467f01a080d0a0691069701a11231414a51ffe04ea1e75052942750f36820029bac2e3412210ca88cba05b388c305c34136509d43bde14ec053c080421cd10e6a86e503740389d326c10c42b542e390ca88c67031918cc8244237b81c9e22070b8b0715440505b102a70171515ae989a1c9f04884d83088090dd00dee07278171116f40b7b470905804df7052947ff83bfc1e2e878e03c881e150b000cfb10ff899b94da006e8038aa6a7832a232990ca4863231290488432a22de816f60cc7424c218c8ef1429fc0a809a7a0dc88dcf46eb281a90dca06e806eb81cc00e6a0e57470505b1119aa3f382d8815382c7414a50ca8867c067b0cc78f100652859f82cec3ee41fc53ae49a722e5c12064d388dcf49e3a1ba01bdc07351112914b8487a14a1194e8ffe52f609ad5460086160310a1b490da886d5467f0341c0d0a06be035a01a3415de88bb46731aad8653a3ff90cb88dba467f01a280da408bb488b8622841f08df85c729a70415c9a9e18bc197208028b8e456ba2b59153c0a9f111185dc87cd211d50bac97d94be0622e4c0e10060d2a9ce9467f1cdf8294228580b424c2a121e893a024d058993260f978244237b91ebc14a112cc97da43fe266e437401cc80ca48ca6533a89a05167e059e07cd28db03e74243d158e86ba46bb21a081a0e0d170693822ed090a849a133819e7829422e39141e0f5e46431a2785c721908d13c37b81c9e073511c4114b92e1a115438ec1afa13741392194e8ffe435f235f919fc06800369036ed318c12211ffe05b802de22e19094861c60a508ffe450b02fe90cfc11a00b5c16260ca88e4f039a9ba9837401c54476871ae4beca62f130522af84c8a98a852f78dbb87ff23d1d08aa0c2f12e1a1af91afc86c1467f01a000d0a0d9e0369035181a9e062144dd0139109aa2ffa18fe17720c429f6f0c45052847ff219e8134e25f3467f01a280da4262312f80243d4c42247a089c25f108b90f4742942329d1ffc8c2f12e1a29180c408d7e46bfa1b010d828c1e034001a081a0e068506dd834f81b8e0d4f032e24d7104ec10f03e5411391ec416e10a2421f80884105a19fc367a194e8ffe43452345d0d1a8cfe034101a141b740d9f036a8197117fc787e114e921a4be4868a467f01af92f6c22e908aa3d1e0d2c868006bf0970c7a3c1150117498d147bf2550121f231e22bf090f52a52243d0a508ca74345234590d188cfe03400341c0d7c0dba06bd81ad0315025ce048f211380ae2893b05af829990cb88ce64289090f42942329d1ffc845411efa15e1183c04aa02b8219a453343ff908aa0c2f0af304004487a22e91176844d02271b118487a41ac221a22ee4b6426be43b009ae52d509af82c123948200217191176a17d10ad88b99106c0b8f130d04004242212150852041c081b0efe07b7a4c28200214a10b8c8ffe52c9229f814fe0f6f056721ae119fc0dba0c540862c194e8ffe526a986f8200217191ffe24c2425c012e812ec0977039f01d701d760efe077f81e080f140f1743c701e44101c0b9b0e15014a10a528ffe5289013a44a2e251c467d895504a8e8a5f077b2283c1df68987051b8958d0dd00702038281378137c89bf444b8183031d422ee08028b8e46e7837f80e541e2248310136509a004d1020b21771083c083e031a11478487a14a10a6418a846dd236fd19fc0685034501a60117688ba422718bc8294225981ffc861a1291a15141e1c8b4e12960421c4896072a039904188194ca36c03292319c0c6407884637063401df68475024227f6d22d41a460dec8dee437c21b940dd00dd7039801ca81cdc8fce194e8ffe456724d490d709ef1460f1de0829423ff91e4e867a0f201c818294214a51ffc8506029d250c8294214a51ffc896f12842141814ec1e210793a19e8eafc14a11ffca4eb4677819e00cf4052c0298062a11e4e8dba46dda33f80d0006b806ad01b60159c856642a283c39169c24510e7f815540f108c7b0fae013f077dc14a11ffc9c3803be248880a508ffe468f81a9445c08c1e0dd6261bd1b4e86820693030bc0aaa09c7452b0295c148c4be23ede7bc625201b4a0d7086b9435d233f80d000682033f01a541b2c06d1068b8369c20f8417e0b1091690d730b5b0317066a829423ff949208ec70274a4b982750f2e845da22e9089a66aa0a50843c04b3092d10a6092620800a403435c21ae91aec8cfe03410341c0cfc0d170693845d5117684844226972e82e323ff90d7086ba46bb233f80d040d0706cb0369c1b6e0ba64942862182e323ff9480686b84f0586ba8d9a8e0f8294286287ff41001121ea4434230011840a508ffe4274a290875fa8238294c26e8ee5c33f86bbc261c26e486e8f1143cbd171c8ffe430d0261c137e8c26523b2179848c81bfa0c1c861a139e3d1a1ffc861a10b00c2682a282b390d708d76467f0341c0cfc06950693a4588244214a50ca88514028a8a7b8374070586e70383d04cc1211090a84004487a233c08d24a320b6406320b21072a0831236c922404848244214a5123e0a3b4313064005bd059986e7a62d1213c1001121e847424ef1275081b06e8071b82c19110c1001121e84854234067b4946410010a508ffe427488ff421b4243611f889085159c85664547010a0206c14a10a6418a846dd236fd19fc0685034501ae00d3008bb42b321138089a44fa0a8a2b3a0dc88dd643728375c0e600e5747e70ffe520aa622d0d2a8d2e467f01a080d7006d2036620cd83980395d1e648e8845d412210ca885b146e70400456721599106e627248143ffa1ffca4085076a1834f86c477008008ace4f7c856682d520e5820021719159c856642a302a391f1c3ff93e1a8c1e0653a3ff90d02a1224f7e21a08184e7c5a169c1062470305c64653a3ff90d7086ba4f78a33f80d040d9606dd0369c0c44860e060f1ec9855723e082bd22ddc32e415588144329d1ffc86be06dd0197116ee06160af505ae0ae320ad093104004487a14a11ffc8409020501118111c048e1197a3cb88312383829428ee10a6418a846dd233f80d14117209d439fe1ffc86ac46ad233f80d0006d206cb836ecf16c7df829441a081b4e8e5e0a508ffe44b308eac22e42e3944ac8c0702f48ad791d58ffe83740457d123e2358463d068a4346a33f80d0a0d9606dd01b54f16c307845d819721ffc868a468ba1a3531d48cfe034101a141b2c06ba036a9f0e90d10ffe867f036e8c54487a8360c22032045068a468ba1a3519fc06820342836580d4006d5362122250b890a1e0a5306a00c3b9199918f0498832928dfc6534194946f2329a171c86544320019090e5c373c385a83da171c86544633818c80bb88c7f198f0b8645bd82de809308cc74e0b018c88b442e390e5407320329232990c84418e08e8870e11ac275e34d61cff46b3090f4294236590d988cfe034101ac81a5c12012a3920f7204904884294a6c18440486e8070f01c941c9e114b42e22251816f486260e6a85723e3018820e608e66437281ba80e508cd2139e1e960d0033fe121e8695069b0247908e4255a0a5286545079829ed147c0cc7439a28c0839ac11c11194440c2e2c37fc20c4232a4f11286fc4dbc273c3a0c366d340e8685034211dc8294a19510e6086e5070b01cd0198e8a3e451f0b164242a70ec6c3c6bc07ff470a032a413b84ebc273c77d418c80b64163a0e608e6743728375c0dc806f6037aa06d86eb262442ee4239c2674319865341ba86ffc3ffc3d4c12b05bf43ff90d2aa2da467f01838e14c14a509d41e820dec8dee437281ba1177c1001121e85c647ff229fc0a800ece030b018850da48cfe034a81af8123c8b7715df0639031e07f186fd81cc00e5483721ffc868d4d4121a14184e06d50c430400501aa6c5036ec267e16ec08a712ad040042e3212e812ec732641ca22c9090d05c647ff21a551a5c8cfe034101b480d9878be12cc12060910865446f70393c0e6a04984c460b86837287308244223bc22ce7dba0a508ffe50c2814a5171ca28d1159214f02010a02b439a21cd5177406e50374037ec0e5405dc48ce2261c75f48ac0453680ae0b8c8ffe45c782ee8134e18ba1145a8a344520076a42c003b5d0c1c062243692369d19fc0682069d81a941a4c8a6a44de14a60a509f4d04b307661141e099e03b023ff9185e045509cd043c446d0a4f14f70d26446522330a510adb160d052845c723ff9449022664374037f80e540732112b017710ed4a272433d014b00a6018a843bca36ed20c406524340031b8190c0d5a3ecd226c0294a89b909d43afa41b81f470ef30528450b0283c0ef2876248311f6787ff237b81c9e073511108452d0b888eda45ad088941dae860e02a5016251b0c98b91b0f040145c72373c1bfc0715039501771367c8601056b22ae80bec0416442309b68200a14a11ffc8866111b01da90884087e020b2373d34f006e803bca88840cf40a1609900881476d414a14464a22f4298221482942120914be241e1ffc869146932349d19fc06820683836581b4e0d76419b048850fa0654855d041690ee8ca68244219511bdc0e4f039a8452d0b8885b205b321f2855b815700bb88552082d05284299062a11b7492df3b3104884713a1c550dca06e8037b0393c229685c442da17d4862d087c432741ba00e54073243cb05dc4244219510e50872a437281ba00e4c0dee039a8452d0b8885b405b38453024c445b0c3c4329d196e07540773061f531a4480608029a78043d8110020b46284d06c2e3943ba204a465322b5915ae85f405e785dc8d150b8e82e3219350c9c863a311b0400421b010e8206c10011b369a3d4342810d808746932171c86544643019040bb88631198f090f47bb01da81d2c247a0b400b3e1f9f046a081b052844b3046c024241005171c84d10268082302ee42e39098c098e42cb0685034211b08294214280a5085c647ff22fec0bf405fc03bc81f200ff80f27075b03f690fe28966043b82e99167668f60c448621460f20b0820021719194e8ffe453f029fc1ede0fa603e522b193de286b8435d235d919fc06820683836e81b4e0db7383f09cf1e8f09cf0f45216a14f70418081b0638267b0c1e415309cf0ec10ffe50a4236d90d040da70310a30bc7abc1001406a9b1404cb9a7c82aa059687ff22bf87e742ce8dcdc10010b8c8a7f02a081f391ebc8b3a063b86d6d30d2165a183c19aa40c019520a508ffe43eca19e90a7c83fc2ee4100541a889bf4210845085c721790179c137221b4637e18cc331e0b8ca118501aa6c50099809af42600ba6833a8cc78653a3ff90cb89341390d14271e8f188b08b907345022a1b9408f40de6090d05c64653a311c0c48325a080085c64653a3ff914fe054007b783e980fac1dde15df072843952395d0dca06e806eb837981bdc0dd640db2120108e0846842481b38423d0bde19cf083b43432343919fc0680034a8345908041d390b383a7e0b8c9a8c1ffd0fd742ce0fdf87a7a16707a743ded0b383dfa1fbc859c0fd504004d8a0103512fe26be1ffc861a160d0c6613df06e446eb21b941bae0dfb039820ee8487a14a1194e8ffe434a836e80dc4091e432e2148416ec7b42311622ee080286e906ff8105909a426de0b8c8b9e0dd387de8374037f80e5483aa14f6870d470f21b940dd0072841d70e5741b90ca750748ffe86ff01cc906e41a053de67bf20dd40dff136f0de6437a21bd50dca06ea06eb81ca01bfe0e6705c7241883ec6065244dba17d42ee418c40c04329a171c865447ff2186809c089be466d1b3a8f870622824422e391ffc861a02da81288417a9b3a137d052847ff2273c7ad43ff90c44857249a70da6824421288844c14a10db28db6467f01a080d2a0d670c458a66854f841684e787a985b705908653a7b3c7ff4301cc15c19511c9e073508a60b868f749ff9830c1d758244214a51c3c0e4f053da256c5c3414a50ca88e1e039a9cec85bb8ce785bd816690b182e1a0a528987051b84f6848f2148480ac28dc79d41ba01c3c0735311f0654465d18d5851b8261c27ac263c20b419511bdc0e1e039a8331d09108529447781498093084a014f7040142442217c11dc049842508128040e886e806ff01ca820c426de0a528654470f0393c0e6a0a7b48a68b8684872818c2434180032942e390dc88dd643728375c0e600e573f8b04014244211e901c419d85bf412210a52865444872121911b608da024c2255c09580a7b45c32336c5b7c2e390dc88dd643728375c0e600e570d150652839907f2117fe194a0a50852009cd0401424421cd10e6a8e6e437281ba01bae0de606e781be0121c8486420b211e011b41262362826ba121e8528428c8405518bc04f90290813c911ae247a0800890f47ff8118008c208c6024603ae81dbe0771477383bb83ef0076a500d873dd005414a11ffc85a805a3816980ef2876e476d228583ff29ee94ffc06e6c0c9a8622436d245a4fb9414a53fec8cfb03bca14a1142c1e3f0326a7fe03ff29dab0f74a31d818de1cdf467f036bcfe647d24653c18e80c707c5e0b8c8ffe4fe0018850da48da7467f01a080d4406a50362036581a4c0ba642f507f643fc81fda0edd05284fe4a14a1171c8a16050781de50ec48c873fad1f650a51055a0b2d05c642f807d34fe1418100ca48730473321b940dd4072806ff81771131c788a0a50863e450b02598ecc42e390e54073202ee219490bca194613747d2a0dca1ca20b8c8ca747ff27e8517b60cdf05d3236590d988cfe0341036180da406de0311219710c180c1e0fb903b5d1db4858002d8815380b8a8726472721b941b9c0e2f038d12bf87ff27df40c449f9802e323ff935bc8ca74f7a0ffe82e322e39194e8ffe460f019941dae85800db782e991b2c8cfe06c301b643ee4064a076d21de50b62054e0d830452d15ae9b3e037401808c384259822e417191ffc86d2467f03658d6f417193ea20ba646cb233f80d227d7e194e8ccf0332858a830b1f1885c7237f80e5407320fb1841880bb88c860ca509fa0ec509fe452b09fb85c72788920c405e8194d0528421e025982414321c0c6a06514898a3999180c098e03751f5282942283c4fbc37fc26e46dbc3de20556021e056682942295814ae7662138e1d823e2e86553e3505c64653a7cec3e2e86550f8d24c803c7e064e45df810f09a9416c833741719194e8ffe45c787ba53e468c1e03328333c0c9c86da46db236dd0d000682068381ad81b0e0da706bb016280c42854d02f70ac682e323ff90c448da74341036d80c9a8bdf021e186f82e327b9c7ff4307832e47b68f7241b7832e4100131161b8f441b88bb8653a1994199e2c5e3d9818861ffc867e4340a33f80d0406d20d690622836f0366cf1641ae10d749ef1467f01a081b2c0dba06d39e2c87ff219f93df01a060a92627219fc0682036901b78f7541b310d0406de3bbd0ffe435c21ae919fc068206dd0369c315018861ffc92813c310ba64eee872146cb41719194e865c4e6fa33f81b2c1d9005d321939230040ee0b8c8ffe46dd21b7919fc0682036901b640d9812310c45061619cf0614030b078dc32e41719159c99790acd0ba64613865c8f25210e43d828cfe034a8622cf5e43ff90d7006d20e6f840b8f0c41719194e8ffe46cb07aac159c86ba46bb21a081a0e0da706db818850c9a864e466f82f6cec8410010b8c8ffe4990020dc174c88bb468ba1a350d040685035d01b540acc85ee0c4304004487a14a10b8c8ca747ff2259808781e520dc7818890c429e7a0f32233f80cfc06b006cb036e8331a840d4244879f50bc012e605d321599184e06ba432e21490dfe410012328884e235b05c64f3782b390acc85e002f704b983cb49a93067f01ad42a6c1ae10d748d76467f01a081a0e067e0cc6a345c1a4e1add1177090f434401a280d2206b8045da1215159c849a056f889e8200217190cfc0d960206a2e9911ce05e0235b1325056721ae10d748cfe0341066351a2e41a20b8c8ca747ff26e58371e064e4311218850cca0bbf3bbb0a160a510ffe436ca36d919fc068206cb036e81b4e78b60b8c8ffe46dd21b7919fc0682036901b308b142e99184e18860c4285c64653a3ff90c2c6dba171c9e250ca904d10bb90c4e062786518f0f865c883104dc850f852983740732860f0622830885dc837201bd88054134820b414a5146e3cda3bba18860a5085c64653a3ff9188e062407fda19310cf44c6e0d04351e0dd00dfe31c70cfe0341036581b4e06224310a1838d6f416980b503f6a1fae85a61f7f047509fd0f9a42d307ca82e3277cc7ff41fa90b4c1f7a3be21f720c720472064ba241913be27ea17ec05f8174d1d7702d30fcf82002243d111c088f09cb08e639f10400499c21211390084693147054e02d88574839305c58294a28f8ea8433f81b7406160cb905c64653a77480cb88dba436f233f80d0406d9036606e5c326c1719194e8ffe46138337c174c9db20c9b05284653a3ff90d4a0dba032e230b8148e1396121e85284900829990a400a46027602479119e13ca194e8d9606dd1d828200a1371136e8421201718b0194f116b1b2d090f4653a28982764243d0a5084a5251b05c6434a248310d0a0bdb036e064d82e32329d1ffc8691469321a5119fc06820342836581b4e06dc0ec0064d82002243d08c00461120d06a0135f05c442e2a2decd2841719194e8d9606dd1d65820021b650db88cfe0342834ec0d2804ce4213010a42424759032e475c02004337c18de1230187d05c64653a3ff90cca0c560dcb8c3e82d102d1c7dbc19510e68073a387b1b3445bd93c7846701279105e12160b8c8ca7469721a610d0406850366036fc236a2e9a0b8c864e4326a316c18de2e9a0800852942e3212e00974097604bb839e80eb8078203c6874090932050e0ea21d4f82da866e829423ff913b61c380ea381df137d012012b771d450e64877c867f15bc8487a14a10a528ca74332014703a6a852a0667019390db28cfe034a8247937941df2121e85284e1d074581df69d1c0e92233f80d2a1201048f2749c14cc8a460ef90d674341036d8e91c1b640c9c8ef643150315c130e09ef446f0f0e8294a19511c1c960f437281498c59c741919fc06d90e6fa193936b60af7077b218a818ae078844c383c3916cc05a2046f17d08487a1a540d581af3123d052847ff270e0e7cc4488200c14a50ca88e1e039a870dc53dc73dce7b4146048f41438294c1df130ce88660e640734d15ee115f437403bd9130e73aa198e8a4e14f71c6b390f0ca747ff21a550d308cfe034281b480db20dbf093506218653a70c47ff4329d1ffc86680667131c8487a51380908891e4d799474835a0a668294a1df13754052947ff27254185e0a7b4310a28fce5f4725c653c71a83908877c4c33a70d824021c8803c2a6eac397a3bda2448271e121e84884294214a51ffc9c95053da28fc39440498425201494123c8efb4e5421468183c0a66431121ad11a0e1b5238201c1b43c4233f8168e06d2376706f646f7237bd0dca06e80375037ec1c0e072a070301378e44c1a941b746f860e1a870e470f21b941b9c06e8038081ca00e080dfe026f03bd938962e3a0b00043c1e0f0dba499c86218e3a03c1d087818670ef9090f436ca4ce119fc08cf34e30cfe034001ac80d62052414cd0cfe034508ba8244214a51dec8a3704c3871ad0dd00dee0daa84988e2e0b8e824422bdc38b40498477b214a5171c8ffe457f83c1d146e09870daaa1ba01bfc072a30d9052945c721bd91bdc8def437281ba00dd40dfb070381ca81c0c04de077b228dc130e6d62194e8695434c233f80d0a06d906df819390c9a8c5738790a664326a19c4292433b8663c18e032e41a00349414a11ffc89cf0ef9051e198f0ca747ff21a5537d08cfe036901b640c4486650c9d04014220810f820b467a0294c1b4831141cd43118452e121e8529451f8299c37ba1bc8123d094614f7062243272193519be47c2194e86ac06dd013f10c72197209108529432a22518147c1899170d05284653a31dc36b686d9467f01ab01b741b0709f908da082d0a7b451d0cc78dfc814a1194e8ffe432726e101b6c86224341019a01ace299a121e852847ff229580950064e4dc201b691b6c8622434001a08183c0689068b8227822e443442944329d0d2c8698434001a140d4c0dbf032e214a11ffc8c2e21e705284653a3ff9114e04b004e321a950d4c8cfe034001a200d1406d206dd811710c449037032e2307844f41a94115c404a194e8ffe434aa1a6119fc06850369036fc0c449037030601971183c0ef643c2a227c270414a1194e8ffe453326c744e3c4880783c6eb10da48cfe0352830bc08aa139220ca3ffa0a528a371ded0cc742d90b868653a32dc0ea80ee60c3ea1fa91b4e9b8f4341010e40a9006ba159d0da74dc221a080c70624e17b62e9a080086d946db236dd19fc068206839b64820021b491b4e86d5467f01a080d0a067e034a81ae80d1a6d82194e86d246d3a33f80d040dba06db045fc32e436e90dbc8cfe034101ae00d026d96109e22ea0da48da7467f01a080cfc06ba36cb06141ffd065c481d9ade857d0ffe86cb2366d19fc0685035c01a1021b466860cfc0695068b835d8081a90da0c4581599085022ea0a508508063b864d88ce01371367e26fe09108529432a21c080e0a0e1e072781cd409bc09bf453da256c149c0b87466d0cc7863b8596835c21ae919fc068206dd0369c88e417902ee42e390ad085f215af08a7123d0bce184d19cd0a53118f1ffd1b3509b9070446e706fe8244219511b9e93c7437402de81bdc073508a5a623024c419350db28cfe035401ab013ae13f2121e85284653a3ff935e609c7448f230b80a341972121e85284653a3ff90a2207c8433d0a668200210d008701036324210360b8c8ffe4d05026bd31d4862144d72178417bc2e9a0a4419721c4e8715438b21b940dd006ea039401cd01c9e0e66345f0ffe435281ab01b5e09c7427e227dd185c047518f705284239014844fbc2bfc3e54100509108b8e424c21bd91bdc86e5037401bc01c1c0dcf020b212f0097c18ad427b218d446fc18505d341001121e9068024d0103511ce12060800867e0206a266811ce694e0dbc62a20f088604359b0dd7072b90628200a2e390978097a03c2226d90b500dfb46ff237fd0dca06e8037501cd01c9e114b47331a6c82e323ff917760c2f0c4105c645ed04ce834521a3119fc0d0706dd01ad03150299a19fe86800d3d049c14cd05c647ff219f90d028684467f01a080d0a0d3f036901b781b3609af4c5402e990bc2188a08008d9646cda33f80d0a068a0342022ed089a1036080085c647ff26a081176844d0206a19f90d028684467f01a080d0a06d2036f0366c3150458a0b8c8ffe4345263a919fc060e231d040d44d7a20d845dc303c61fc2e391bac9a6b46eb8180817fe0e570bb90695123d05c64653a18900c4c13f2313017120dc88dcf49e3a1b940dd00730039a862608a5c1bd90dca389e080085284473811c8081a90f0433f212c4d1dc19f90d028cfe034101a441a5c4a3a0d5006ac04eb89f7824c22de8c46434fc4d742668206c1a10206c10011b2e8d9a46cda1a001a0e068506ad035580d086902343a1002081a89d7047389f786cb2681d19fc046830db116d0d4106544663a2dbd0c82063505a706518663a13440c8268a2171c85a802e2a171131308bff030105dc8328218d02ee41005171c8654425e025e8097c04f64503a3198c58c19f8310c10360d2a8d2e467f01a081a7e068104d7210010b8c8996086582e9930ee103622102e1e090884854473189e82e323ff90bf46312121e8d964366233f80d040691069719eb8200217191ffc8436021d010352852868442fd017f00d0a0d9b174d11dc4813194f82e32329d1ffc8c0e06078620823501520c5042479240208e6090904ea1ded04004487a14a10b8c8a7e053f815041d1e0ece07b781f290f9c8966021e02b1d0d7086ba467f01a080d2a06c4068b82479117488e6025485948275079a82ac040d82002243d22ea88bb4cd9a33f81b0c0d8f0cd4866e8081a90f0467fa12980952068003628595823a0156008a205964836a1b150d001a5a121e8695036202479094c04a90b2b069148c1194f8cd482298206c10011ffe044d041b810680b602c5e1efc8f7b420022b390acc995442a401560813c10010a5089660cc6a33f80d1406b808baa22ed159c85664214020dc08a843c2121e85c647ff219f80d2a0d9606dd0247931501977468ba1a3531d48682034281ae80daa0ace42b3218850bc005ee174d04004487a45d511768451025301035106e041a056724698241414a132c23ffa1ffc90fb0880030fd26aa42de231a98de329f0f3e079d995683452345d0d1a8cfe034101a142dfe0d26036a812110a6018820f348f2e329705c6456721599151e0aaf174d05c647ff22fdc0bf22e9a1ffc98ff45fb817e40a508966021e064e1080085c647ff212e812ec077c46178115409c888ba4c6886a582002243d0b8c992007a383d3d0e82076007a722e991b2c86cc46cda63e919fc06820342811a80d140d2e03420103511748451123d04004487a171932228a7e053f83a3c1d9c0ac7435c21ae919fc0682034a8345c84ec1001121e85c645d3236590d988d9b467f01a080d0a068a0348834b80d081120085ba118008c2120a1dec0e7f075f01e60231a1e56121e8d9643662366d19fc0682034281a441a5c0684048f2480423b808e609050ffe461787a287ff21a290d1a8cfe0342836e80daa62d608028b8e425e025e826c4115045d436590d988d9b467f01a080d0a068a069701a1085bc16d4c64413a8294c13a83ccc4ce434ac33f834542e390ca8864106430331d0bb887354374072a85bf0b8683728383827b462688a5c17f05d34180009a20652439821b940de2070931650454123d138715cd0afb1ffd0cfe0340036e81b4c18a80c4506e80e6b0734198f047c0a0b0641198f06a506dd0403c32e41005171c84bc025f04f58547040d82942329d1ffc8678217905ba12ad0471081b09cf0f490468090b0ace48d30485823a011a887842ab8206c261c4df41ba038ac2de8663c1951194c8652466b819d0663c36d8326c26382ee4375c72bc1840337429ed0a4c331e18b42e9a0b6a331e121e85284259012c048f461f8200410010b8c8ca7435283658174c90bb030484b70272c1719194e8ffe46070303c61f4316858b413044d7c15f03de41001090884854974986885b30498839505dc87ff2459431141a44242c137123380c070bb9102b0db312de081b04004487a14a10b8c8ca747ff25eed12bc0a5702588257c2f88182a420502238111e0754020101014242018484c2722e3c177e060d27830ca7499e233f80db2064e4332934382e323ff9305c133c467f01a380d380d3f036901b6425140c3e4326a1939174c9341462b818b01b2e846c04c301a00120e89af034f01a98958c17191ffc8b8f268f06010bb905c64900a1a550d2c8d2e4697a1a6119fc068003410341c0d0a0691069f81ae00da406d9034801a780d4c06cc0352036fc0c9a864e4315060390b904906080084884294a1719194e865447ff23ffc2f9c8c0e03328197119bc0c6f081ba18e40c700ba6457b83d790f9c8a7e053f81d240ed007b907cf81f451f4e0fae04078159408ec07ca4483a2d1c08cc09ba09a4a26790af809af47cba25f8142e17d30663a1cd11cdc86e506eb838380e4c06f804f7a14e00a3805c445bd84988294a2d9c1474114b48a409ef89e68ffe8244214a50ca88525029301261198e86f846eb8e6e8200217191ffc84ba04bb039e824028c2f088606968200217192f688807040702e5817365b1a0b8c8ca747ff25e002f26179f0bbca303c0c1205c805cb830f92e5a86d246d3a33f80d040d26024221215119c5bfe0800890f47ff22238111e0754020101014281816c6430a84604952c1001121e85c64653a3ff9181c1779422302238111e04020202850302d8c86150952a36d90d040d17116d040042e3229f80808080f02e502e68ad1c10011ffc92100242212152ec288ce0a0605cb50c2a12980206a10a4109c17654bb20329d0db2064e4332944e8945233f80d4a12c009c905284ba725d682eb81702258112c7096789ba8653a5d410cd009ba4351233f81abc06d9051b213c4327456c425825d1a1ffc97224b9f856c42e8c8cfe0b7fa1834b96414a1194e86b2036c829990c9c8a4723e1040042e32329d0cd0172c467f01b580db2064e427882efc0c609341023505cb5253012a54427040d8b7595858487a1719194e869506dd05bfd123c865c45c781298923c1001121e85c64b8524af8123c84710253011c811cc122a0b88233f80cfc16ff4206a2e3c10744efe194e86d90945019350c9c8cce274305284653a56c425b6065c4b7ba31582dfe8cfe035904a289c4c243d0a508695035283658123c90bb052312788294219390db286da46db233f80d000682034a81b841ace12ab14cd040042e32329d1ffc880e040785b5d181c0c0f032c830f90da48da7467f01a081b5e0d2606db0121125d21936080085c645d3248401b2c8d974242233f80d000429023a0239c109c06d9035301b60201e4ba2080085c64b2b229f82d701585425d025d80e7c0eff03c681e382bd295f22d4304004487a1719194e840904470223c0ea8048a05d324840248e0d9643662121519fc0682034701b640dbc064e432e22c3cac5410010a5085c64653a3ffc2b0a84ba04bb03aec0f140f1743c681e442bd295f7451f8291c0a400efb4b3e25a200c9c8665032e24a08a274329d1ffc86d9436d24ce119fc06800234036e80d6c065c460f054d8294a3ff92ce8062246d3a1a081a4c0db62c6f0ca74b3304ce0090a864e4348a1a4919fc068006dd01ad80cb88c570b03854c8487a14a508cc0937050b8597d0c545816194e864e436ca1b6919fc068006dd01b840cd419720800890f4294214a50b8c8fff0ad1a12e812ec0e7a039f03aec1dfe078203c503c5d0f1a078e03c8857a5091215f20afba28fc148e0520077da58c919fc0691036c812150c9c8466031501438b024243d194e8ffe468f836e80cb8960e032721b690db89338434001a1408cc0468049b81b840d280f0e433521211183c047643c2a16440b6216140a0f03c1d0b00584615ee161109a68f0782d3015389bf457fc294c14a5194e8ffe431501994142e16062a6d0aff1ffd04660294a3bd9146e04ea04c3827bd1c1c8e0f4372837380dec073403870421c956c14a114cc86b2467f01a949a4c243d0a508ca747ff214a8126c051a0242a5700348c243d0a5095da032721b650db88cfe034281a540d4a0694048f21211148c04a6138d090f42942329d1ffc95c80242a1a451a4c8cfe034101a540d4a0dba06b382479148c09c749598a6682942329d1ffc95a80adda14a809e215bc467f01a941b7411c7138f0d5e146d05284653a3ff92b62065c4523830b814cc89c7491186b28487a14a11b748dbf467f01a140d6406982a390a46123d0ca7462b833380c58152408d904004487a1719194e942c0ac4a1028111c088f03aa01228174c92100923836590d988485467f01a080d1c06d9036f019390cb88c570316046c87ff256152af48aff283d040042e32329d1ffc840d433f2476519fc0c0e060781b4861f41001121e852842e32329d1ffc8fff029f015000a82074903b401ee41f3e07d147d303e9c1f5c07ca4a4da535d0c5415344aa08513919fc0d3b035101a941b74065c4523830b82a8e0a66449b014602670048544dd019350d248d2744e3a18e40d000d0704cf234e80d420986135f0d6646b3a1a000d040dae0693144c8653a199418ae0f9a42d3054dd1ffc84660a1b815f07cbc3ff9090a93cf1a4d090f42942329d2a348c570667018b02a48046c0242a1a451a4c8cfe034101a541ace5472121e852843472347919fc0680034a83598123c8a4614cd090f4653a54340cb88dba46dfa33f80d0a0691036c81a60090894760c9b052847ff2291c185c14f0099c012150c9a86914349234991a4e8639067f01a000d040d07069d81a880d4a0d5f06b381a8414cc89ba04e3a2679135e84f0146d05284a75a33f81abc06b228c1090f434a81a880d4a091e4487a14a129bc0a6646b3a1a081a4c12110909090f4278826e809ca84a60242249243494243d0a508ca747ff219390db286da46db21b7126708cfe034001a080d0a0466068f81a540d4406a506dd034781b0e06e106b381a50090894b0048f22918094c0a664a5a81971185c43320a508ca74334814640b1011b2121e85284653a3ff909120468049b024dc1f348a6642d30291c0a40065c423b219a90b220c1e07cba15380b624dfa0a508ca747ff2521c0c9c86d946db233f80d040dba068b8359c1b4e06224310a40dc0cb8866805332138845d4243d194e862a0a248517c28e68cfe034881b480db20484481b819350cb88dbf434281a60123c8472047313a18487a14a1194e869506dd024790cb88a46081ba36991b4e86d4434001a081a0e0d5f069301ad0090a92ac14cd090f42942329d289c8cfe06dd01971148e103746d3a1b510d040d07069301ad0090a893614cd0691036b0121508d008cf0c610ca747ff2315c0ccc066507cd218890b4c0da646d3a1a000d040d7b0693015c0090a8f974233015380b624daa121e8da7436aa1a080d0a0d26034681215093422ee15ee140e0a138100122001036080085c647ff229fc0a800c2f022a81885206015e60b8c8ca7456724d490d7086ba46bb2303819fc06820683836e81b4e0db7081b847c03274100108144c6a0b8c8b8f02e4017240b940b960999047bc23b204844242a4fa10800890f4202811d011ce13cc449b04fb80c9c86d9436d236d919fc06800341036e80dc20d6723cd05c6462b02efc26cc12db09d0864d82002243d081a888e044781228248e13da462d83168245e846c46dd233f83474329d1ffc864e436ca36d919fc068206dd0369c0cb8860d279b068206d3830bc61f41001080a047126a906e806f7108783722373d0dca06e8039301cd483241939248e4a12121e852842e323ff927381384462b02f1823de126849b3012150c9a88ce09aa22918094c0472047304e85185c0c3e43692369d19fc0682069d81a940d4009af24870ca7432e231f91b7686800db1052842e323ff9177e060d032721b691b6c86dc434001a080d0a0d5f06b381a50090a88ce0234828d814cc8a4626a908bb46bda1a0068b410010c9c9360436e210700d0a4d3e26f0108708a5a1ba00e380e3e26e506f646f721b940dd00e3b038e0161458f43ff9185e0455057d822e90af4902f0d1505904976238ed2052421e0db28db6467f01a081b740da72483064e45e3a1b690d001b3a121e85284653a245c148c08ae0921865c88ce86d58487a487848f43ff9159c91640c450694090b06801af70ffe457d0488122c82b3a1ffc8c2f138f0c2f2479068e036c848f832744d04254a48f2194e8ffe4617042ed221419720d4a0d96085d84e5867f06d2836ca1b7119fc0685034a81a5099341001121e8816023001184091a0ee603bb128f867f01a54900c47f424181201090b0400441d020dc090a916f117705c647ff217880bc0064e48c0062282002243d0812088e0447812380ea81120492381a290d1a8cfe0342836581b7406d5219f04004487a4651159c888e035ca1ae91aec868003410341c0d120d170693822ed090a849a020d089e8290011d824244b04348c156008e8056542ca240ac35c41b941b9c0e2f038d117788a5a16410dd038fa11ce4b9e18fc193608e831fa080085c642ac810a8174c848446cb233f8348c11a808d218c2109e271e0a508ffe4523830b8187c86d2436a233f81a0e0695035a048045334329d1ffc86a24352233f81a0e06d206df11c88653a33380c9c89ba436ca33f8351433f80d4426ea15b415d2194e8ffe434aa1a6119fc0685036901b641b7e0c3e4327230b8199c1972138c89f6133d0472123d04e1135d100814f704f1146d090f4294229180a54091e449b866a82e32329d0c9a864e42f8031bc09c886a54353233f80d00128a46dd91f08653a19f90d028cfe034101b64251486de23e70cfe0cfd1210120f12010909094e14cd040d4238891e82e323ff90da406d9061f22f6c326c19710db28cfe1b750ca743692369d19fc068206dd036d80cb88c6f0c9b04a609cb040d44730233848f4329d1ffc867e4340a33f80d0406d2036c81b78187c864d466f865c8653a3ff924ae8cfe034a836e82402065c4242234990d28868203428369c0db80c3e466f864d8653a3ff90d2206d2036c81211187c864d4900a337c0d30865c43428dbf83400dbb83400357c51b414a11ffc8a470617123c8806a18e44cf41719194e91ca1ffd0c5a062d846c82e323ff909ca86a54353233f80d0006d2036c8365c187c864e45df8ba682e32329d177e0c56032e214a11ffc8a470617030f909ca86d2467f06a5867f01b481ffc8c2f241b05c64653a3ff90d2a8d2e434c233f80d040685036901b640d980dbf239904a621990ffe48f7a185490642be8310c329d1ffc8691469321a5119fc06820342836e81b4e06dc23e9090f4294212c412be247a194e8ffe434aa1a6119fc0685036901b641b7e0c3e4326a193918de06650cb905c64348a460d0b8c869448e321a14177e06dc0c9d090f42942329d1ffc8936049b82999148e065c462b114f8200221b810ec10360b8c8ca747ff219f90d028684467f01a080d0a06d2036c81b781b36064e45d322efc18ac0c3e4617065c82e32329d1ffc8691469321a5119fc06820342836581b740da7036e02e99187c864e46170315832e41a08366429991a4c86821acf04004433821bc206c14a11ffc8966057f810f009088ace4693a341c6bb445d86d3c2e9918b4193a0a5084e91ffd06d5445d21a14346c2e3909b88be609b10400434081a802196103616bc127a1ffc8aff021e045d522dc2b3a15fe46361b2c2e9a213810ad085ba1a290d1a8cfe0342836581b7406d521e50ba6467f0d96861f245806db4315c327410010d020d260206a11d0483c45bc242c16c415b415d60d04349a0a508ffe44b3010f015fe22ea1174916d1a4d06ba43410d1788b486da867f06d9867f06ac83400d878309066e8374037b824c415991b4e86820d750ba64307062283410da78244214a50ca88dee070f0393c0e6a114b424c2171112b605be053da336c663c1ba01c3c29ee0c1a19aa0d4a43320cec331e0b7c331e1c9e0735080405c58374070884f7a38390e1086e5037401c040e0a04de137d06e81bfd04004487a14a1081a891e4214012c045d4243d0938093a0cd5052842900283c4fd4321c0ca2840145c721cc11ccc86e5037501b900e500dff02ee2418809a209b7443d021fc20b41001121e8446044708b782942329d1ffc9037085e06228487a329d0cb88dba46dfa33f80d0a06d0034c0307d089c247a0d0006a6138f06cc434106de886506f98294a29e8201085c2439a21b943934373838f41719194e8ffe433f243d8856c1719194e8ffe434aa427119fc0c0e06079016852389c7881b90c9852704ae820024018487c14a10b8c8ca747ff21a290d1a8cfe034281a880d4a0d9606dd01b54206e10cf0869a17440cb410d8429610658200210d4816426e808aa0ffe461784e5860f862287ff230bc861c14800a1027de08008409075790c984dd04e5826509ae86e70e4e82e32329d21868c0f085da40ec32e414a10b8c8ca747ff230fd0c428c0e033c865c82e32329d1ffc8c0f211504004487a14a12140040d4229010d41174906b0259091e829421719194e8ffe433f21a050d088cfe034101a140da406de06cd908f8487a10e420d0106b123d052842e32329d1ffc8695469721a6119fc0682034281b480d980dbf081b819710cf2103b0310a18545d3413782704115445d412210a5284b4025b0498837b237b90dca06e8039801ca820c4329a121e891e429421719194e8ffe47c3032bc174c8615061fa18850a6408bb42268c1f8487a4130653c14a1096008a71175052842590113045dc30bc310c40202e24319c2ee42e39180c06000bb904004487a14a10b8c8ca747ff2412c081a8452021a822e9096004b20299018890c428606030a82e99196c247a0800890f4294217191ffc8446044701d501d5e045c45d3214c80c2a1886121e8ca74246865c829423ff90cf2060d0c45052847ff219e0185c18861ffc8c2f022a857a8369233f835f410e40a922b3a0872103619fc1b121374271e0dca1bda174c840d46cda1a1434241cd420100ddf06f70393c117c845e4244217110b8a895a02510498835f233f86bd41b4861fc14a10a320a0e14cd052847ff2273c4e3414a1148e0ffe461704e682680416824c222bc20b414a5200a19522004103619ee0cfa198f090f4340a1a081a5c247a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20403 24498 == neg 8 ||| neg 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| neg 84 ||| pos 87 ||| neg 90 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| neg 84 ||| pos 87 ||| neg 90 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20403 24498 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 38 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| neg 84 ||| pos 87 ||| neg 90 ||| pos 103)) (b8 : f 8 = true) (b12 : f 12 = true) (b22 : f 22 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b84 : f 84 = true) (b87 : f 87 = false) (b90 : f 90 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 44, 79, 90, 169, 174, 181, 206] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| pos 22 ||| neg 39 ||| pos 45 ||| neg 84 ||| pos 87 ||| neg 90 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b87 : CertH5.Sinz.extAssign p w 87 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, false, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b22 b39 b45 b84 b87 b90 b103

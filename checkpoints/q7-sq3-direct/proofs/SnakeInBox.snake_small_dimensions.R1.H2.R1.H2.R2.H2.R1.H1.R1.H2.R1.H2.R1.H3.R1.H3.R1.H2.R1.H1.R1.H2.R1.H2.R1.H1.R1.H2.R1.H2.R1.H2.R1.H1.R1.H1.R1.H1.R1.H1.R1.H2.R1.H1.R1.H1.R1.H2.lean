import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 10939834499) (.fork (leaf 10939850883) (leaf 9866141827)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39035280089091) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))))) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 79791760605869319544422404) (.fork (leaf 92919001325703) (leaf 110511187370119)))) (.fork (.fork (leaf 110512261111943) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (leaf 110512261111941) (.fork (leaf 110512261243017) (leaf 1138699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 42332338626565))))) (.fork (.fork (.fork (leaf 42333143965709) (leaf 81000834017453136196747268)) (.fork (leaf 95118293049477) (.fork (leaf 119691183116071077963448452) (leaf 119691183188135269272494218)))) (.fork (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))))) (.fork (.fork (.fork (.fork (leaf 43433863553039) (leaf 43432789794823)) (.fork (leaf 43433863667727) (.fork (leaf 96217938911367) (leaf 120295719821861886777966726)))) (.fork (.fork (leaf 120295719893919480815894662) (.fork (leaf 120295719893927177464438922) (leaf 9346855575561))) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140))))) (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)))) (.fork (.fork (leaf 117108525703317) (leaf 117108257235077)) (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109330011298504329281668) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (.fork (leaf 30238650327047) (leaf 84023517438318590189256710))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))))) (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 118209782210711) (leaf 122713866717090412655427718)))) (.fork (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 48929945346069))) (.fork (leaf 48929945346057) (.fork (leaf 48929945329673) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 119307280507017) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251)))) (.fork (.fork (leaf 3959660571) (leaf 2080595987)) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 1812094987))))) (.fork (.fork (.fork (leaf 3959644179) (leaf 3959644171)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10671579275)))) (.fork (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 10403078283))) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))))) (.fork (.fork (.fork (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51131384569883))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389))))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 106113677910169) (.fork (leaf 123708011454623) (leaf 106113677893785))))) (.fork (.fork (.fork (leaf 123708011454621) (leaf 123708011454617)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))))) (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 88255274414894044227608610)))) (.fork (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414894044026257412) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 125905424130181) (leaf 125905692565637))))) (.fork (.fork (.fork (leaf 1368103) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047))) (.fork (leaf 56628540137479) (.fork (leaf 88858040197222780681601030) (leaf 88859811120685952419553314)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005875364007))))) (.fork (.fork (.fork (leaf 127005875298439) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 101716168335525) (.fork (leaf 128152926073696271925018760) (leaf 128154696961127348041973896))) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))))) (.fork (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 103915460059301) (leaf 130303739125925)))) (.fork (.fork (leaf 103915460059277) (.fork (leaf 130304812884139) (leaf 130304812884109))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))) (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105904807) (leaf 131403384971431))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105015105904783) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446953) (leaf 62126769446929))))) (.fork (.fork (.fork (leaf 106114751783081) (leaf 106114751766697)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 33538661834773) (.fork (leaf 64325524299827) (leaf 64324987412501))) (.fork (leaf 64325524299797) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 34638307680295) (leaf 34638307680279)))) (.fork (.fork (leaf 65425170161715) (.fork (leaf 65424633258007) (leaf 34638307581975))) (.fork (leaf 65425170161703) (.fork (leaf 65425170161687) (leaf 65424633159703))))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 93696104730988573316399126) (.fork (leaf 135802505322663) (leaf 132384387839312852956790934))) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 66524816023607)))) (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719529))))) (.fork (.fork (.fork (leaf 106115288719513) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (leaf 67623924883483) (.fork (leaf 138001528610971) (leaf 138001260044443)))))) (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305)))) (.fork (.fork (leaf 8657575999) (leaf 4362575929)) (.fork (leaf 4362575921) (.fork (leaf 8657575997) (leaf 4362543153))))) (.fork (.fork (.fork (leaf 8657575993) (leaf 8657575985)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609)))) (.fork (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 17248559293)))))) (.fork (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808731320451) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 55530236715013) (leaf 55530505150469))) (.fork (leaf 97926681115943860034904130) (.fork (leaf 97926090784102505085681668) (leaf 97926681115941660810297348)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97926681115943859833552900) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 136617030250594996665729156)))) (.fork (.fork (leaf 136617030286625992707948676) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))))) (.fork (.fork (.fork (leaf 47833655336967) (leaf 98531217821732469624815622)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135)))) (.fork (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726))) (.fork (leaf 1646665) (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 114912455614661) (.fork (leaf 128107132035271) (leaf 128107132035269)))) (.fork (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 59928551710789))))) (.fork (.fork (.fork (leaf 59928551710733) (leaf 51132727140421)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 52232238784583))) (.fork (leaf 52232238784527) (.fork (leaf 61028197556239) (leaf 61028197523471))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 1712209) (leaf 62127843434573)) (.fork (leaf 62127843434569) (.fork (leaf 62127843434513) (leaf 62127843418185))))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 62127843385361)) (.fork (leaf 140244250453817950360633488) (.fork (leaf 140244250521373594172883088) (leaf 140848787191137255437123730)))) (.fork (.fork (leaf 140848787191138354948751506) (.fork (leaf 121510330785989) (leaf 134705007206611))) (.fork (leaf 121510330785941) (.fork (leaf 134704470319301) (leaf 121510330671253)))))) (.fork (.fork (.fork (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 52232775720983))) (.fork (leaf 65426915254295) (.fork (leaf 103367511405016791359471638) (leaf 135804653068499))))) (.fork (.fork (.fork (leaf 122609976631447) (leaf 135804116164759)) (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 135804653068439)))) (.fork (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 66526426882121)) (.fork (leaf 66526426882073) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)))) (.fork (.fork (leaf 123709622509781) (leaf 119311441764553)) (.fork (leaf 119311441764505) (.fork (leaf 123709622509769) (leaf 123709622509721))))) (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))))) (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 68725718491165)) (.fork (leaf 105180088500219139439820828) (.fork (leaf 105181121531399715726983196) (leaf 139103322218709)))) (.fork (.fork (leaf 123709890928797) (.fork (leaf 139103322218653) (leaf 139103053717661))) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418639))))) (.fork (.fork (.fork (leaf 52232641437727) (leaf 69825364418591)) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 144476007398866557538517150))) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212113) (leaf 141302345490649))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141302345490641) (leaf 141302345474265)) (.fork (leaf 141302345474257) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)))) (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))))) (.fork (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))) (.fork (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067))) (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7181459523)))))) (.fork (.fork (.fork (.fork (leaf 7181459491) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))))) (.fork (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328745918563)) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425509))))) (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 65427989127267) (.fork (leaf 57731273482279) (leaf 65428391780451)))))) (.fork (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227))) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343))) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 147498100659037338362216648)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728683) (leaf 1941613)))))) (.fork (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 68727060930637) (.fork (leaf 110016824868412175078228012) (leaf 139104127590573)))) (.fork (.fork (leaf 148707174052606756505026764) (.fork (leaf 148706731317236538923385004) (leaf 1957999))) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))))) (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 140203773452463) (leaf 149311710749391465442230478)))) (.fork (.fork (leaf 149311194236051052899713198) (.fork (leaf 1974385) (leaf 62129856946281))) (.fork (leaf 62129856946257) (.fork (leaf 62129856946225) (leaf 62129722695761))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129722499121) (leaf 70926084153425)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438643)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867061) (leaf 66528306044981))) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053)))))) (.fork (.fork (.fork (.fork (leaf 136905641205973) (leaf 139104664461525)) (.fork (leaf 151125025727869210456785076) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))))) (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 65427854778423) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))) (.fork (leaf 140204310323415) (.fork (leaf 140204310192311) (leaf 135805189939383))))))) (.fork (.fork (.fork (.fork (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790)) (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))) (.fork (.fork (leaf 66528440393833) (leaf 66528440393817)) (.fork (leaf 66528440295513) (.fork (leaf 66528306077785) (leaf 66528306077753))))) (.fork (.fork (.fork (leaf 66528305946681) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825207992))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 250)))))) (.fork (.fork (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615723) (.fork (leaf 8389615675) (leaf 8523833459)))) (.fork (.fork (leaf 8523833451) (.fork (leaf 8255332459) (leaf 8255332411))) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))))) (.fork (.fork (.fork (leaf 16980599027) (leaf 17114816755)) (.fork (leaf 17114816731) (.fork (leaf 17114816699) (leaf 16846315755)))) (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293)))) (.fork (.fork (leaf 68727732019261) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245789) (leaf 139105067245757))))) (.fork (.fork (.fork (leaf 139105067180253) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663423))) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))))) (.fork (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))) (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929))))) (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224555201)) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4227337) (.fork (leaf 4260105) (leaf 4276489)))) (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))) (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))))) (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127))) (.fork (leaf 4325663) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4276517) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4227369)))) (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))) (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4309291))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4358447) (.fork (leaf 4210995) (leaf 4243763)))) (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))))) (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4358455) (leaf 4227389)))) (.fork (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4260159))) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))))) (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4243787))))) (.fork (.fork (.fork (leaf 4292939) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325)))) (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292943))) (.fork (leaf 4309327) (.fork (leaf 4342095) (leaf 4211031))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 4342103)) (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4342105)))) (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813)))) (.fork (.fork (leaf 4211047) (.fork (leaf 4227437) (leaf 4243821))) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))))) (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989))) (.fork (leaf 4325757) (.fork (leaf 4211071) (leaf 4260223)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292991) (leaf 4325759)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4473223)))) (.fork (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613))) (.fork (leaf 4505997) (.fork (leaf 4407695) (leaf 4456847)))))) (.fork (.fork (.fork (.fork (leaf 4489615) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089))) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))) (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))) (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643))))) (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4424125) (leaf 4440509)))) (.fork (.fork (leaf 4489661) (.fork (leaf 4555197) (leaf 4407743))) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285)))) (.fork (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287))) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4506065)))) (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))))) (.fork (.fork (.fork (leaf 4473301) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4424157) (leaf 4440541)))) (.fork (.fork (leaf 4489693) (.fork (leaf 4522461) (leaf 4538845))) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695)))))) (.fork (.fork (.fork (.fork (leaf 4522463) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4440549))))) (.fork (.fork (.fork (leaf 4473317) (leaf 4473319)) (.fork (leaf 4424169) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4489709) (.fork (leaf 4506093) (leaf 4407791))) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424181))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185)))) (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))))) (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707)))))) (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))))) (.fork (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14227767307)))) (.fork (.fork (leaf 14228217940) (leaf 14362001419)) (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979))))) (.fork (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))) (.fork (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))) (.fork (leaf 1990795) (.fork (leaf 10200743955) (leaf 10201751576)))))) (.fork (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075)))) (.fork (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606))) (.fork (leaf 12080021523) (.fork (leaf 12214255635) (leaf 483347))))) (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14227767315) (leaf 14228283476)) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 1794067)))) (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))))) (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176)))))) (.fork (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 116558433779736))) (.fork (leaf 117657945423896) (.fork (leaf 14698086424) (leaf 123155503644696))))) (.fork (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))))) (.fork (.fork (.fork (leaf 13691543628) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278)))) (.fork (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003))) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155)))))) (.fork (.fork (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (.fork (leaf 95669054717996) (leaf 98967589650476))) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636))))) (.fork (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 116559775957036)))) (.fork (.fork (leaf 117659287601196) (.fork (leaf 14698250284) (leaf 123156845821996))) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16308863020) (leaf 98967723868206)) (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022)))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 116559910174766))))) (.fork (.fork (.fork (leaf 117659421818926) (leaf 14698266670)) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494)))) (.fork (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556))) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))))) (.fork (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 116560312827956) (leaf 117659824472116)))) (.fork (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116))) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564))))) (.fork (.fork (.fork (leaf 12214296630) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046)))) (.fork (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 14698332214))) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236))))) (.fork (.fork (.fork (leaf 14227767355) (leaf 14228611156)) (.fork (leaf 14362001467) (.fork (leaf 1794107) (leaf 15033172027)))) (.fork (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 942139)))))) (.fork (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14227767363))) (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 14362894422))))) (.fork (.fork (.fork (leaf 1794115) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))) (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990851) (leaf 112163608428616)) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 14698479688)))) (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))))) (.fork (.fork (.fork (leaf 116561923440716) (leaf 117661435084876)) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876)))) (.fork (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196))) (.fork (leaf 117661971955796) (.fork (leaf 14698578004) (leaf 123159530176596)))))) (.fork (.fork (.fork (.fork (leaf 14227955796) (leaf 15772319828)) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 14698594390)))) (.fork (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214))) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xfff3055212a81cce075203c083c6d1e3e0f26bfcb048047ff9828108b40488072f81d440eca8ecf076b5fe5824023ffcc0e28a17050d039d80e780759078301f081f0c0f9607cba3e681f360f9f03e8182349d2a1f160a9c5d9703b8b82180cac607f10efe07a82988299820de8db644e781b189a7778fe1a9e8cb7034702838139e5afec0e485802e70221f81f1c89cf02b410ee43b8d78ae0e9c3ffcc05a85803035a1e14aa0e1e3a1ffe6067473f175943a443ffcc0c2875c03b337aac9d2a1d7a1ffe605c47db23eec0fc17f96169c8fff301918131181c0c0f0304018240b540ffa6fe4227380a52052605278f4c462b43ffcc0760ff707fd81f681ffe603c03f2380f40cac09cf07ff97a681ddedd98bbb90fff9ab1054ea9956002301993a54139e5fc847e7a3bd90b197b269d2a56261ffe07dc03fe33a54bd721f9a169edfec300ea2ddc0b7805ea074b81da40fb80ffe2fec81de5139e4e9003f33770eef8d806d1e357f6ec03087850793dfd28200b8039104c075c03b403b5cbfb24e9003af3763ae7043ffcc0080ffa03ed03ed81ffe4e952e86a1f91bfb37662bfee600147df5fe585a7b7f9516f40c0e03ff0273c9d200fcf6e87b7f66edf439f81d2c0e9b03a717fb5139e04742ff717a843a0c15a6fe4d7f90398c3ffc10fe0e5e073303a3d0e940e9a04e7dfc887ff97f651cfc075c03c281f600fb487dc07df5fda84e7dfce84e7df9384e783ffcbfa4529342f503a580ed17f460f2154561f7407fe2fc50ff787ff83a380ec80fef47fb5fc8aa795facafdfa1d181d8e078c03ec01f640ff007fa27485e91820037ee50818075003c201e4af8142d39bf5885b103a601da81f7e5fb1274a8fce82a70879cb9c084ca043f5c9e820021201bf2684080205011041cee073e03a497c5d17745f9903a037e710a145d941d0f06562f4d1765c39841538a9ee073042b3012a4a8b83a1e169cdf8545af83b381f745f8a03bc33a54bb2e1f9608e84e9503f2b7b250b195d86bef4875807c381f10befcce9005075e5983b933a540f8c8b1aba115f7542a714e909d2a85e2be310400424037d85102e08b6045b83adc1d76df176fb403a7916344d47b9c10a0e1e17819b008f285802e70210c2a4657d7114d60fa76ec78195af5457c7dbeaa0fa62c23b0fd10cac0a0ebcb75f512e9e97a85bb537a6a08008b4e429b029b814de053802020203c16ac0b5b2f9ea1950200c8728436317a850d8a0a0e1db017946e625790cb9c084302f8e81958178c3b606ee321f510d8486c54507015a01b0c06c6070701c441c7e0db60394041bc76c28a5702970283c0f728f5f65e181e91b4af6bfabe2edf1a1f4d0ace028515abddb0c1958bd897a8674bf7b221ffe5ec72f84a11681cbc075203b321da4be1a4e900ebd054e2f50b32a1159d62721ffe5ef843a801e100f180f1b478f93a540f0cdefc42c602c68bd923b6ab9c08c47032b17a6aa1942d3d1ffe5eee45bb81d281d9e07fc6f7793a403f34153af5d43ffcbdc00ffb074781d941f6c54ce42a70311c1ffe06562f4d03bbdbb997772bdb28746076381f641fec5d8242a75e91820021201bd9a88b6045b83adc0cac4e9529d2375690b000b1a83754afd274801958bd87762e0cad7a6a0cad7b06090284900733dd8385075ec1862397a6af50c311cbb420fff274a97aa0bd7087fc6ed007ec82c407f187ff97acc0ebc07e447e3dea287ff97ab80ecc0fef2f4d5ea08240b7aa9123d32da0b101d86bd345e9cbd410fff075d03ed91f760fa76f4d5dd0af4d4dd2aee65dd687ff97730b9c0ddd6bb390ff62eed8fc787ff82838bd20874603c601f641fde87f807fb179007e3c2d39bd1885b003a4d6fe820022d391ffe5e6544ab0255c12b4073203c101e101e368f2603c33799c0efc9aeb2e702ed811e1e86c542b4179990d8c04e806db01ca020de10062a242283c1dfeba592db696dd50a325b77489e5b8082185d95aed40efa87ff979801d1e0fff28730fd6820021201bcb684400220d0c4af2cb43987edd7631bc828d4f46ab27a68196e06602f0ea1de87ff97908bc828d4f46ab232dc0cc006660336032fcbc488b0e2873135483f4c3ffc43c21f6a43bf7612abdb62361ffe5ce042c0178e50f9885880f9304004240378b9102e08b6045b812206df00e9e43ab214126b1c3ffcbc548f9742c407c887ff978501d1e07da0777a283af0d5761143bec3f346a7a3559196e06600333019b0197f354a1ffe0f6a6ec22877d1aacb683776904004837b594c0b100b0e036ca36d91b6e8d8603630363c1b8c0716255286bb97a8c49b304cf212e0bbe8ce922efea102aef9c195808008b4e6ef9229b80a7007a447d7376e43dcc1cc2eeb439a86d51761218be8fff2ef19777118f6063e03a503b3c1f3607fc425482c680fd88656ba2d0c5f47ff831dc1d340ed603e8177587fdd77610e8c0ec707cb5d9b87ff9767ee705773d16345dd02ee1173810fb176ea14d776f61ddc0ee710f25ce09e4517638bb7c5dc32ee317716ecc421f8773576f487e9623610fc1de6090284900398a2c6ae70421f877b439fc1d7407e0bb3d0ff6bb370a2f0236127491a7e86a04350a32dc19740660033601a381a0e0d16023ca14a9700954c20c03627208008b4e44ab812b00cac0ace29718f0f8623cc8e82b45d55858d5d1bab93a2c68773d746c777c3ffc0ec85d2d1fdf0fffa9a10b1a043f5ce08d75dce0858b1731176c086c56a6654adaec6dd3d843f0e9f82c65727ab93d88d87ff81f911f4e07e607e381d781f9f75ee0cad32a21d2f75c2baf40fa703f303f1c1e1c074004e7975dec23c273c0ad244e589d15d724f4d087790cac0a0e9a8915a6032b4e028200a3ffc08200411043f8397c0e780748474b03a6cbac4ce9503a0a16203a24273c159c54f203a0b738110fc0731432b4346ae70210c00cac4d47450743b88240a195879005d4b448f01da40ebccd55074fa2c6ae8ec317dba72dd43463d83a5c0fcc858c26aadd2aaea021d059aab7496ba788ff607e3a1632c46d74e8ba39743e0b1887a2ba64074103f303f3c1f8e588d6e8f4e02a6aa97494ba5687f907fb03bb91635623687e85d082e8ea1de509525d1cba2d0481424803a5c0e9c0731458d17472e6241602e8d573810861031a162e3f7e141c062c4f4d097390ef42d3d18bedd0f45ed817b817bc5d040fcd588d6e700fcf87ff81ff01ff60fef2e6207e487ff81f311f3c07d2b823548d02b414a480ef285092e7ea13a479f43cf9b7b00f576e77a2ee870aa40bd144e954990d8c5cf007bfb13783db42618812d73b1b9d60a071eff5ce61e7d46a0451d026180d8c0ddb09c554d707abb21608d40b855205ed52785a7a317d1ffe5cc4460701828182c0c7a074d01d381dac076c079301f401f7c07fe07fda273c0cac5cca42549732477b573207edc2b3a4d4d43981dec850924d5498587ff96fb8b9628a17073b01cf00eb2078103e103e5d1f340f9f04e795bf4188e06561cbc94470b6ae1dc6169c8fff2e4d216c40b64074c074d81da81dae07d107fd2273c09945c1f436301ca0200c5c9c6a5d81de9aded5ac2b03a5bad0ef50b4e47ff9721916be05b003a483a581d9c076803e703fdd1fae89cf062381958b9125088b90f04a92b7e0778ac0ed914832b1702c139e04014240a3ffcb8d4881f043f81110088a091f072f8399c1cfc07486e39a1424a5261cc609945c6b0398a12a41d0c85681e8e1627a9bed439874343ffcb81c5c5f03b281d981e3607cc03ed03ffc1fac8568b19504014240b70fd08b408ba045d81d480eb80ebf6e29a12a4a1ca3a7ea1cc05682a4683a7d0ea88509047db6f441b568daf4755a36181b1e3c2d1e18838a80dca3c4c68e38f51a64bc1001169cdc112b7e9709512ae0c472e1b214ca33fd52b90a025c3202848eda823a0283cb83ec37003630e8811b6c0e260394044256db405a56e0f36a8ae0e319fd0a645c1f43630db687d5c1b16e01c12054112317e080084806bb3222d8116e3ba42a5721404ae68850921b84d6383ac01e081f0f6236080084804204d0c88272829980a5804ca0274839a86e140ef7b8030dff038b587c83cc01d50b7f80e6b2c46cd5682b4143980ea80e6b2dfb15ceec654120518be8fff050f839e80f98848c063b583d8200a12051ffe05642de82116811740e5e03a901d640eb8076643b403b5c1d7e89cf2a4696f5c1d5684502dec36272a7654a2292d413a00ea8dbd34254dbd2ade894a4874fc1426c2d4311c139e048047ff96ee5142e0a1a0287039d80e780eaf03c081f081f2e865607c72e5e4b7740771689632630aca6fda609536d5e169c8fff2dd5a16c40b64074c074d81da80fa20ffa6dd695e803bd412a47c996d5e08008b4e47ff96d5912ac09570256025680e640e6703a801e081e368f1e032b03c3da9460efa42741594cb6ae0eda450701df90900db582a2da283c1dfedb6d2dbaa14600a325b77465d03478b70086b846bba32dc0cc0068606731cc686372306832bc86864687a32dc0cbc0cdf06bdbf1d868701ae61f0414a90d1c8d1e465b832e83a0c99ee46875a498240214880a2205122daea1a250d148cba032f019c00d7206c00245231b90bf00c2e51f904804b4a813e509148c2e23b543a51def0509b25904004240362ccb69c840a0220011040e93430a08008b4e47ff964710a6c0a6e0537814e01d6c0f8703ed23edc0808080f05ab02d6c0cac07d44265164c01dcc8a0e1da7932391774593c4298814c814ae052e050783d7d0f72d94803d2212010f30dae64363038980e50072c2d7f214880a3005192d28a32e81a3c0d6b2d8581229092404480230168ad0d708cb7067381a6481588496455ba305c0b200fab45efcc57866fa19c519cc8cb7032f0198019dc0686034c81af00d080d77025a59d0ad42214440a245af1466fa19c119cc8cb7065d019800d1c0d3a06bbd9cc82402e94409148469044f8e1cdb2b08cb7065d01a641a756556090086c506cb81b901bee0dfb06ff81c200e2c0718038c81c84b3e45a572d42214440a245abf063721ae10d7286ba46bba32dc1974065e0330019980cd8067a0344833980980048a4b4aa11a46f6684ec031304798240217e0185c5ab70245211a451f8bb6a561f0cdf4338219c519cc8cb7065d019780cc00666034701ab81ad4067a0344834e8561e8d770302357bd588a8562446782f7c13b40b2e02260315908ec0fab422ca1118b52805a46ce621652a6441005169e87114389236180d8806ec037501365099804b604b58139116fc841442ec085f8240214a92d0e068e468f2347d196e0cba032f0337c0d10069c035c01a6874a6da654318017e076800c2e1622a15890914ab0f45970113011560492046782ad90b21315a0900da5146372120808d2089f1bd9a1900a0a485626caaa1850165c0beb943b0522028c01464b4a28cba069d5a488240219c019de0d0e035c8122909680c6e4230219687ff833681a3c06a006a7035781ad65a3c02b0a2cd908d805822e33048042261689474a6848a445581180b45686b8465b833b80d0c40ac425a0313813bc89e708f344e2463721af90be40cbe069b8ab7862fa337d0ce28ce6465b819780cc00cee034301a640d78068406bb812d018dc864002f90872d74222196455ba15690c088fab42c1022f8088c059005f58bbf91f5cd9fa4388a1c491b0c06c40727036ec18feca22449b02cdc0af3315a0902ca1c42d2239390b380d860248a36e849b41b650db486dc46c301b100d9206e90388839581bb40e5b03951670d19be86704338a3399196e0cba032f0198019dc0686034701a641ad406bc069d01a101aee04b42ce6214880a320c6e50e5ae8449438edae18be90171622a31b9165c0c9602d2231fd164e3eae0802848045a7a317d74a23a536cc20266d097004c404c382df908288a86055522a6d15d459a10457a1118089004d9426b2122917ce09bf028c011a418fed958459b832e8194e86897a27048047ff8227c1156048a428881180b3128cba068f034e81a9c052a428c82cd80ac08bfb055ba1a651a6e8cb7065f01ae00d7d138a0d3440aa455ba305c17bf53c60802848045a7a317d099804b604b582df908288a97161ab659d0898089f02722138509148beb05fb0269c0a220460063fa93c1164e0c1702d2302a9165d284a090088af4224012290a3004692cac232e80cf40689069d013000ac489f745f5c3a2834d01ae4b29e056142b122cb817f605a442c8055a834e234ed196e065e034701a2887a0dece0bf404501d18a28bc1a748d3e68cf032e80cc03a51033f01a0a6afd64e120de8db66c9a0db79d9b240190e50872943630363c0f308716961704a90284964b114cf53a6a6d8900647272393d0e50872a46c301b100d8c06c906d5837180dc206c5038b01b720ce43ffcb21c8ece03e703fdd0cac0fd76b7e100b40ef084a9028494db195ea1fc20800848047ff9633d116c08b7022e01d600eca86561b85163901d3c8a0e26b1b63c90a620a0f03ab327451d5ca1df46270353d87be8cb7029101a190d2563a120de8db646dba1b181b1e07160d772f51893663a9e93a28bba05dd9599e8a7c11d00952050929b62f46d1c9c8e4f439421ca50e548d86036201b181b1e06c906d5837180dc206c5038b01b72bcfc3ffcb11a07cc032b135591ffe548d287303bbd0a123bab13c183ffc1e76d8ba631d236d91b6e86c606c781c5a58643ffcb16858b624ba07aaa26c317095bdc2eea31bc100509028fff043f81110088a091f072f839f80e908e962a5d019581d0cd0e629bea1cc5095205091e8e16274b0a134ea09d239ae0a480a4e0294056912d0e06b8435d235dd196e065e0330019900cd80cbb067355218240a317db08e858e058f031f81f8ed84b2c3b157e10e228e2646c301b180d840e2a06ff8f518aa58855642980f7b9150cdc260ac807ea6a46960741ddc84a902848a2100cac586a2c27161a69bec13a479d5614079ccbf490357235790f52c4ca465b832e81e7485220683033bc1a1c5857047fa36adac952752080088be03da313784330377b10ec09de85dd151e6478c19687050910b9b5d07ea6a46821f8aec03bba09028c5f6c0c22878143e048c063b01f19b07a85651f1f04ca032b160701e8e84e82c0e81dc99a8c050907c7b60a493fcb8550797ad0e90d8c06d006ed838f890bae3ae177421df5e922353d0d8c0cb703680376c1c7c06661c75b217607e4283abdb4f0b47862570128e48f8f832b15d990ac857986bf621404148c05062bfd028380a0a0a072c04b02c1a4b4f5e6466084a92a2da40191c9c87284395236180d8c06c906d581b140db836bc144a8f5b832d15fc108e804a92a57214b014bc3c1c5de8013a6a6fd5d800a1454f345335522abef229980952106f46db21b180d8a04ca2bdb0ed801dd4d65329beb51e476f55ed0099457b62beb2142410fc54ae633149d1877534df5086049d150efa353d0d5086a94355232dc1974065e065f01a180d1c06bc0344819c40d7406852a3c8f5e41dbcd0c05eb3a3b7d795244e22753031b9781a8c2e7e2b04742b80d6ab82990299c200c8e4e4727a1ca10e52872a46c301b100d8c0d8f0364836ac1b8c06e1036281c580db8579f423a57619ea30ed809aa6099e44cfb26cc845c1dba4ede577b2bc1214c814ce065a032c832bc200c8e4e4394236180d8c0dc6036281c58af08077467013140cb90d282d17755db6aefe07744284d762abb12283c1eecd5ec941705310533012a420de8774436ca36d994168d86036302ee81b8c06c5038b157b043be8f7646a7b0a61196e0430a701575f423a15d84a1cc1f862be352ba09945701ad61575b4298812a4adf01dd2aea407e16baba21f877543ba90a12467f4274134f87a741328188e573b270121dd10a120bba10efa353d0d528d56465b819780cc006660338832fc0ad03a2f42181471c2be256670f4d05682b98214040a6005322b9a210c29bed5cb593a2d4c145dd552eab7d0f961ae58f5e60a123bae7cb0bc2d1e1895189a38f00ae0802848145a7a3ffc0a720a7603e201f641f6c85b607d3a1958ae040ee74254821f80a1257051ebf21bf91bfe870046c301b181b1e06d907270389822128daf08030169578d8b6c511ff57030ae3d4ae832d4dd3a8728faaab7b01958a512d6fc1faf0531adf105682b2d160188033534ddd1c29987caf57d2169c8c0f03040182418d407d103fd016a816b406312b7415b291fb48568a9e90501050783db90f808fda432b028bc0ad056d648b2232d90cb88cb7065d035a80d120c56423b04faaa57951897b0e06664667232dc19740cdf034403438878c96339d1306562b5c841bca95c900647ed21ca10e5285680507135a50d8c0d8f05dd01b140e2c3b60ad630db646dba1b181b1e06c5038b0ed807a8c4a1335dd0a0ead570a660837a36d99a78df42ad4c8fba07df83ea9139f57c2169cd6654607818200c1207d103fd016a816b407ac427415a640cad5a2608603b604362a273c0d8c0db60394041bc200c54ae47ed2283c0ad00f6e43e0359c64d95594c93a28fda45dd015a0139e5667450783db90f80d67124d92459110d40431065b219712d000cb7065d035a80d120c56423b255a833323339196e0cba033c81a2019de0d0e2af7a1489ab9552b97228f492169cd5f32b161593117ac0bd704e7819581fae8568030221ab90d628cb70330032d819be0669931b05310837a36d90d8c06c5038b0f519e91d59210cad59264b0cf51aa1cc1faa139e06562b1e214c414cc106f46db21b180e2c3d461e92143987a752745ac6850e62af603d391eee84e80507d08682990299c200cd5ec0394343980d8c49d01eef04302b13358a109d03d5a0cac50e6802b3b60436121b151b0c06c606f701c441b6c07282b0421590139e561347ebb26c90cd28660032b01ac4b00d5845ac2041beac1ed37d0fd510062a572283c0cac50e607bbb57b2075557d0abf013174f3704425200c0ace1f28b5304141e09cf03f8019586d2c3f996af607bc8240a317d0b1c0b1e9a930534791107ce04e783e3d0ad1269a09f4b7eb09f305881fbd558d45e30877d0c4c0d4f435421aa50d548d56465b832e80cbc0cbe0330019900ccc066c0347019e80d1206710342832fcab820480687304590ab8a08ef6ae3014a90a3054c00245213a8124c255a64e58456829155c282002235808d3031e795423be145e040042402877d177e062606a7a1aa10d5286aa46ab232dc1974065e065f019800cc20cee034701a440d02068906bf819c419fc06ba0342832fc0a54d5960275013e521fa897a023b011a411d6081a4245224a812ce083b6873053e82402405c0a220c6e495d0122909a00c9e449f09bb82002120143be8bbf06a7a1aa10d5286aa46ab232dc1974065e065f019800cd80ce7034701ac81ad406bc0344834e81a9c0671034c01ae80d0a0cbf2ab12235808d2081a4245355a00a54d5460513553382910146413dc1eef46372190862b4100109008fff047b211e5105c081a421301090aa8e8522028c8146018dc848a42300125009d4255a430c81890166c06465f8e82ffc17f64550158d163242402877d1a9e86a84354a32dc1974065e033601a381ad40689033881ae80a5490170288831b943ba122a18dc860e06170c5682360186487ec1b180d8a040145a7a1b901bfe07167abb06c60368036d81bac0ddb8d53551820df040042403266022c80459422c32725124c106a771b0774477395349be843ffc0e680ea6078383c680f1c879103ca019589d2a0f0e6a82954110a134dba9d2a0f0e42c4078aaa7e2195014ce0659065793a541e1cd36f78570c47032b153e0774b516e09534dba0ad24a0a650b44e5a4d0d4ed9ef8d4ae874b4e948200a1548152c54cf173504e99d1105280ad2351b5d2cc1001169c85360537029bc1f6e0404040782d5816b6ed461e54845002fd126f9a9103f4944ddb46b0268551e4818cba590ad24685a69e07288837b34f06db421f8777c25bc20a43ffc93cc1f920d8c072877210fff274a87e48240a393d0e5486c40364836f80db8faf67910db6a080084804230011849a9a122a142ce8d2169c85642a58b523517ac0bd7032b02f188782301a1fae0bc69a974a097f670c47a8b706c24362a1b214ca08d86036301b241c8e07280717382a8240211400bf41912434021a050d048cb7065d019800ccc06ae033801ae41a7c15a40457a1811089005f202ac0e1dc245415a276ac1001090088b6045b88ef820021a010d048cb70330019880ccc06ae069f15189115e8604420b01560a35a10ea0bf404501fa4b51b4a358467e4268019990cd28cb7033001ac631f41490149c15a44b4381ae51aec8cba065f01a0419fe04d08c850459422c241ac111e0448044d90c2823a4e93a9b6210c0a6f25448473b03abc0f0207c207c303e681f3e0656274a81f15139e3e5842b203e39a6f90c1a08008b4e432b150510818095604ab812b012b4073203a801e101e3c0792274a81e19139e3e5842b203c3da8628a0e043f0eda862fae9641deebb60436121b15a5c60d86036303be91bdc07282976831b90c8005f2063fa28fc14d48510028a0ed5d0efc85900caf230681a1e8646432f0d7b85a734f1d0b620c0f03040182418d4074c03b503efc0b540b5a063393a541f9c89cf29ed8f9610800856407ed221f876c0877a436121b15a0b2498c06c301b189364871106db01999199c8ccf465b832e80cbc0cb6067d834980d4c0cef06870336c0d6c537b03f92ed18a7b807ac64e3a152509a00856322504daa7b30a0e043f077a8240a18a9178c087e1db021de90d8486c546c301b181bdc0db629e401245147c0a6a42883573a8040f3f85a734ee116be0749076703ee89d2a07e544e78f9610ac8160147eba1ac522b726caa742526c29d214e9ca7608fa644e7815a69bfd3a54a750a1df46a7a32dc0ccc09cf05674a14a6a2cdd28200210289d2a1d0208008817274a8ebb84e794e6514d6073e075b83ea9a1cc087e1dcf0400424034e4908140440022092e06861410010900d387440b822d8116e4d475f2c2283811decd62876d3e5842b214dfc81d4a1df46a7a32dc0ccd2852169c8b56775140c6607e21df82c10f38047bc12a81ccc0751078301e140f200f27274a819581e1c887e076db43983c441005169ed34b42550256c12bc0e6603a883c180f0a0790079393a540cac0f0e44e7813282bb0c11d46e32371d0dca856403c4236180d880d8f036c81ba81b5e50e6278eb231c76dc1001169cd29f42060255812ae04ac04ad01cc80ea0078103c203c780f240807040702d5c0b5c4e95032b01e19a59a8bba05e303c3d8cfe856404e794cb5141d4c921db4ceca077d2644908a00680465b819880ccd474ea5c60efa5e9221b181b6c06f8039414c25196e06b8077ba317da5ded2a34687a19000be4065e063fa35ec147e0a6a43bf214400a280c1a213886468240212050d0c0ef76977a1ae51aee8cba033001a2419cc52f8451d028f81dfe84914b4a928282402120514d4877e42880145013bc849142301bb8a9768657c637432580bf04aaa0e80a3bfd145c0c2e027cb3a3d76d41a2a0900991242fd011400d0086814341232dc19740660033301ab80ce006b9069f022bd0c08844802ac017c80914b8769a9909cf2950211d0141c4ba942c1119fd1e1e85641da614b04322c3beaa5588cb7033301a440d3206ae053f818150c0cbb33435ca35dd1dee8cba03300349c19cc05491d5d22af80ab022be0d700ef75a1d21b1876668d5e465d0343832be0c6e4e8883258e80ce1d476d549a8a4d809cf032b14a01a5064e9503f281d001d760fce03e282b389aaea1df46a7a3559196e06600333032fc22c92852159c3c735e188f0b47898cd4a43bf07de0b49935ac7d3549f12d260ee65da70fa6a74a81f940e800ebb07e701f140ee8ce0245dd02f189d50ca7742b209dbc944e46850f4d0a6b274a8fa782a7144a4a3385258453581cf81d6e0f8607dd03efc0f4a8faa4273015a00cac4ed51e188f0b68e4c1201139e06562924a28680a1c07c207cd03e7c0ee2b87550efa1aa1197406817ed3048045a7348d517ac0bda03a483b381eacc67f47eba15902c0286ae4228129ed196e0448066f81a007fd8122a0800d228420501d307074a1df45e30353d196e07424331019980ad1296608008b4e690d214d814dc0a6f075b01f780808080f05ab02d6c0fa88568766d04006844147890ed407ac43bd2fef070eacea845dd03f69905e86c602fd011401b6c0dcf06eb01348a3f08cb70331019980d5c08af64d921811111e51ed42ac010e90ce0884e082a2620867d81a008cce84d0204da26ed092404b8051782679202a1f02090084814223011200914c667449b832dc092286ae028a3a5e8200213288cfe856428e922018080c0eaa61532f0c408a021df46a7a32dc0cc4043a08b151cc07a723b7970ea8bba2011c8589e188f0b478c8bc4c5fa4a120117760bbf10efa353d0d5086a9465b832e80cbc06bc033d01a0419fc04d0233f229180a4a3d2b46279190925748bfb044f019190b22122a109c158a19f6867e467f233fd196e0cba032f032f80d5c06810354835d80c08cd5e48df067062868672823a010010900865605071464508140440022081d240e994316139e5189453583adc1f0c0fba07df943987d541001169cd12c28bda14d814dc0a6f075b03edc0fbc0404040782d5816b72e42169cd08824e8a2eec177e516a45ed03b381eac8fd742b4058050d62866024c6141640cd326ba169cd14f4607818240ed407ac47ed215a008a005fa24c614164a2a886664667232dc19740cfb06778343809a043ba137749b264d72459109a0a1fa1977040050efa353d0d5086a946ab232dc1974065e0330019980cd806ae0693834e80ce20cbf2898a10181d548ebe50eaa15a00b04054902280e8c50bf408af42ac0604a873045901e9cc67f42b23c4c83e103e681f3f447209b45117473b01f081f0c0f9a07cf81958a23e89cfa23907715c3aa2eea75dc283893a2be8b50efa4510347410010900d0ee440b822d8116e045c048783adc1d9c076a020313dc40cac0e9e68440283893a28bba05dd8877d7a488d4f43542273c0d8c0cb7065d1358d0d1c067a03448346c0b040626026001d810ec4a55a0757228ea149d438d14d6073e07dd03efc1f54865628722273c0ad126969ed03b9e169cd0cd45af02d7c17ac0bd703a481958139e50d827b40778a33fa15901fae8604682c81ab90d628cb70330032d80cd3359a0800848067b894138a180840a022001104139e50c242b40742a272b1a0c457d42181dcc065604e7942208cfe8564077528cc093b68bba10efaf4911a9e86a84354a1aa90d8c0cb7065d01978197c0db6037c019980d0c068e035e033ac0ce206ba0342903f10edcd0984224022bd1dbe844e27533c0d8200212010902848a5586a24dc113e088f0248af0350a2804250535228b8147e39830941050605e349db84e782b3808008b4e683d214d814dc0a6f02020203c16ac0b5b76b1504f5a1d21b181b6c0dbf037c038980e5049a62182a2838177421df634c0353d0d528d56465b819780cc006640333019b00ce20cbf26a9045900fd28459422c32725872216901eef0cdf4338a32dc0cbc0666065d845924d94120119be15aa701b49a61e6d0b4e42d88303c0c10060903a6016a816b4077a432b0283893a28bba05e3119fd7a488fda42b201b181b6c0dbf06e7837581bb606f8070f838980e380e3e039401cb0139e0f3f4200a1205169ec69827f434020879e8491451f089a414d485a444d3026a809a8099f46e32371d0dcc8d86036201b241c5406ca071781c04a0120b7e42a082aa91734857004230105110b4042e8a4304c49ff3040042490145014d48a2e051d028fc0f80b7ea459713f41196e067903440f4b4e834100509028b4f61e7a1245147c22690535274059d0a0bf6027227a61114c05da020a21508555412059f9884c427f081245147c1d073a0304014249014509f6a0a6a420a228b814740a3f042381f016fd48b2e27e8232dc0cf204c03a0d066606b5126c99422315a0802848145a7b3ecd122c0514053533a05147e2a0c1bf533ed40828c4df04c3826791b8c86e646c301b241c540701161e8b7e84b581129e89410050902c3cf4248a3db9126e0a3e1134829a93a0285a4428813e490970098604c381f010828841527cc126c922c88431065b24309196e0460815906664667232dc19741d06423040aa8200a1205169e8c5f44cf2138909c28dc646e3a1b99193e04a10453036180d8806c9020a21bf00e120e2a0365038bc0e02054204b582df915548a9b5465815f91734856e04d5884685a7211d070eacf5845dd02d680cac0bc627acca7e85a733d6116be05b003c803ee80ffc0c471c3aa19589d2a0bba05e301f959ac8ceb47a490b4f462fb3d3916f40b7b0305030581d340ed607934e968200a2d3d9de6882702550256c12bc0e6603a881e14081c081e05b7016e8139e4ef442a713bd8823a95d842b201e211b8c8dc74372a1b991b0c06c406c781b240db206fc0375037d81b5e07250380823fd11fc88be278ea17a079d28c5e678f015101554857c1537057089fb04004240212050cac4ef745df8877d1a9e86a9435523559196e065e065f019800ccc0cee034301a380d780671035d01a14197e40fc43be23bf90a0a4ea6040d212d008484ea10457a1229088c09371e89049193d6cd3085e3135503c453a4078741005169eced04535814e40a74073e075b81e10139e4ee727480fa782a703ea90ad04ed5276f8311c0cac246a9a610bba055521c050d9206e604cf226180f7486560503c937a6aa258351a9e86a9675d0d5686238e1d517744eca275fa159253bc100108184e9503c32f4910d8c0db6037c01c301c4c4ea71def4ebc5da713aec7d353a7509953abe196e065e0330019980ce20cbf840f06c606db01be00e180e269d4f3d244363036d80df0070c071313a9c0cad2a528d3127620800888f0417820b8561a851102952277989c486629ad404ca274a83aec139e06562513ca9487df498582a74e7d84e7c58682c5454e8503014107adc273e7454317d18feb7ea432002cb890fc15a62c341411c7342d390f3c0f3f16cf0481462fa28ac0c9313fa0902a6b254828a830248c1001169c8fff0623819580bc44e5342550255812ae04ac04ad01cc81cce075003a901e040f04078403c603c6d1e3c0f1f03c903c9816ae4e5d429882998095209cf02b4cdaca72c03b69141c0b0604e7cd3d823a0273c0acc4d890ca04a9885a723ffc9c628c0e06078182018d6074c074d81da81dae0f2707df81fe81ff4ce3f03bd212a4139e05699b0f0a0e05830485c58908d6a435b235bd196e065e0330032d8199e0cde02b4c9d985a723ffc9c328749074b03b380ed0079007dd01fe00ffc05a902d6018c80c680ff7670e01de1141c0b0604e7bcfd82548273c0ad335e69c164e0e2708938510e8d37f21ffe4e020747cdfc87ff83e589c043e5e1ffe0ec727010765823a02838160c09cf02b4810e49ad436f710eac9cfa6e9337ed09520730074f01dc4139f279a9be28e7a03ad03c1c0f8807d203b92f4400f9289cf93f309cf26f601cc01d3c077193cd4de726f2a11681cbc075993cd087f072fc9e9a6eb12a5c9bc08eb707c349e6a6eda3c180ad23cfe22a707c8a4f321d441d9e4d7a1e88c1d3874d03b580fa1279a99d21f5a1d76074003ba21f980ebc0f0e07d383f3c0f8c074103e2812a4139e4db60af8936f44ede4aed42c00142493f0e1d60ac849fc42180142470eaa76f02c04aed880321ca10d8c06c513b792bb50b001ab587a504a9058d05a4820022d390bc44d9c44ab0255c0958095a03a803c780f240b5702d703b69160c043973770b4e66c9a16c418d4076a02d5018c40ef48a0e9ad34d9166b58ee6a6c730071160c1de29b188b069b174d8a074f44e885074d7f82c0115303c4d35bc0c528d6a435b263b9196e065e021b4535a55ba1001090088b6045bbe6282c049fb85a722d7c0b6007e543f821788803885800583115303bc41600160c07f262a7077a85833b3fa2a687409624235a924230d3e22c83a2f1faf4a94952d4d617cc3128743bf21df49438479826849ae85a7217e42016860445cf017005b3c2c587efcfc5a07543ffc7eb415a24d1c15a21d6c13a1e904160822c81e345e722f668b05d2ae840d42b3882b42b3a2c64da0c6ab42d1d0a682d1a10fc3a7a10fc1dca139f32a2080085821ed10f43c3c68916495350ace78c94c8f976506c60362bb608743215a07db2c027028481ce17e9244de07373279439d41005169e8ace2670a14e40a740a7602df016d81dce84a907d52fb65804e087e03cca13a40a124d1602aa21bf91bfe8d86036303938200cf9560902bce65fa481ab91abc87a5465b832e81a0c0d0e03eb333a499f086c606db1340108c807b04248b13786cfe45960f7508ff436b21b101c1e072002b922b9d164e184a1b5c06e4047f223fd117c046403d831378433007ba44c30cf4d13348510025809de832c840190b440e4e46c3038381c7e06120ae340ea4218133481db60eea5f631276d804e43331fa4814c420de876e476f32da06db412a493b68788601390cd07e92077c477da14242bb08dc6437221b951b0c06c606c781b641c9c06f806d78401811fc88ff477f313780f008a3a13701d018200a120508240826045d022ec1236048e072f01d480ed84c9342c01329d159d0d1a1d3e84a9028492ed408fc8dab46d7a36181b1e0e2a03729079410fc3d46056703afd7db2875462e18fd24755d2ed01d3e84a925dacb0785334bc1820022d391ffe0a6b029b029b814de0e7b073f03ad80eb8078507c381f600fb487dc07df01010101e0b5605ad931a90a620a660254841bd1dcc8db6436301b1498d88ace03cc2fa258a543e99160d2bba98b80fa64b4992bb9160c05800773331780a1244e91c2e213a22c2c14c893e30f4a97848580262803b99769f2bc670c8ed5e090285a44388a36180db206de7d7b047402c103eb91f56cbc803d232f150900848142b201f5176d2bb4c03cc210c0087008ee023b013a4874a3b36452b814b8141e07b947afb2f3497cc06064302a2f7c17d605f8063721ae10d7286ba46bba32dc1974065e0330019980d3206a406b501a2419cc4c0b4597016700ac2844c04558227c156c848a51c08124881588491460b81b691b6c86c4036303768873084c409c90481462fb2fe10b200594059382ad921ee8937028c012456f6686da436e218500d8806c9072d81ca8d72c16910e2287124713236180d8806c60384838a81c9c0e5706ff8f51897c88c1721d0818a90c287a620d5c95d397b70c5f43032181517be0beb21cc219283d30861e18ff06ae46af2357d0d60bb8c465b832e80cbc0cbe031281ae01af4069022712b0f82f90144853ec86064224381a826d12f150ac8b97e3cdc3b6086e10ace76a93b4f97654afd25dea57d495472cea97744ab725db95f1820022d3909552ace83a68b1a7be304e90ea949a842b40ebfa583a11d097528e5e03a901d707a1e11641f030ebf820022d39967e8a6b029b029b814de0b66073d81e140808080f05ab02d6c95dc854e25b392e3c0f72ba92050792a950d8c0728080312d15f2c52e010fa8848042b4017c853ecbb5d0e5481819089006b04245232f80a3049f20ac8f96209008c6e435c235dd196e06600336033b81ad40ce6062d32dc811ec937324a10430021c01f510ad00798425a0860c76aa900661d1ae5f8363343a83180878496968c2e028c818b11ad486b646b7aa6c1196e065e03300337c0d700d5f066f12d3d087007d442b40f30820b01fd42d950480495b223d9124e49420f72cb44050792d010860467f42b23b588299040190e5086c6954b0ace770d4b1f259e32a5c3a052ce909552cc60800bda21e879074d3c689164255b87a6895343f1a08008b4e44ab0255c12b40b5702d7076350f0c8a5b02990401908720e4f439426d110d8806c6735f040045a732c2895fa41d34255025580f081d8d4299040191dee87284394a1b181b1e06c5038b0ed807a8c49b335dd0588257e81e26551d2bf909540e66075301e141db6cab720e9a2c6878752bf1159d139695d84aed453581d701dcccaee458d4af18803307c10e50924f6d790509043f0defa54b45a4daed52b96570c1001169c895604ab812b012b40752955f4ab7257110fd20e9c142474fc100509028b4f656022098117408bb022f01d481d3ecab703af22c6808fc8dab436b236180d88070907150383c159c4abb0316231690ec2861412e70305c15ce854107632aa585bf52ad483a6cab6255b856243ba42b39175412010904089a93b505698029054e9559040045a72255812ae04ac04ad01e1016ae4a981db541d3458d21e5851d12a950d8c072808031d0183628ed8214bc100183a6bda21e87878d10b100b0e08b201fb911ae3ddf1035050935c9056989cb087e058d387585dd0178817764a8f458d079aa53f221f8356a8ebb03a003e981f9c07e503e281b1543be86c606a7af955196e056403334a24a53ba15901e7f29e208a005fa21dd860483cc4a6a8200af95583c406c606d701b880dc807161e920f1b111fe899e614c4589a5298273c0f3c21df46a7a1aa10d528cb7065d019780cc40666033d01a0419fc4a5907974a58a51b04008795213401d4e05fa1e95c6828240a13687a4886c60368036d81b9e0ddb037a038981c7c079a63cd224580f3c040050efa353d0d528d56465b819780cc006620333019c4197e09cf2519a1008080a043a21f709cf251703cb81e6c8ea791e30a07079703cd91d4e3a2f43cb321752ab413684ede493792c3043004e7ca14862fa31fd94388b37051f8d028388c317d0c8005f2063fa19190b20a49a2bcc91440ccd458a08b149b31e7f10540ac11164423b021a80862065c55cb90c29f8b49fc84e7913e865b2197119768cb7065d019780cd806860344819c42c670f1a142e07d181d50ebb89c70ebb42b4c56282b4c54e8d5aa1b153cdc06c60394040186db4c01e169c8e7e03ae01f081f6e0b560b49914be274c1cf01d2c074142b4c4e88274026187a3c86ec46ed236180d880dc607158f5184cf50e9e0e9c112422b4273df4e5275011feb8e422e5b8db86d5b232c6d7c11b0b8cd0f0a0e9c1b1614bc19580bc43ee11e71c1878200210a0b44c1001776e120208a005fa0563a1a711a748cb7065d019980cb8f1be09d204e80795326c90ccc8669465b8198019f606b10268463ea0be8b4f822ca11610890088f7813048042280ffb021dc22be09d21e82934c3f6e7a1e116482b9499824d08877c711a11647db30d4f4354a3559196e065e0330019980ce20cbf931b05240527014a02b489687035d235dd0cbc0660065d8339822c8e8be0d008681465b832e80ccc065c08b23ebc823a02b3809940fdb47b7a273c8a30065624bc0141492ea84da249bc97385dd0141492e60f5a5e18c67ea4b7228f892de44de0f8309867ad50481626f01f05130c3ceb4812a1bc10d8c0d8606db036ac1fcca23a09230481462fa1f851e9cbc261e44b1a60774c86c606a7a1aa51b3606d006db036fc1b9e0dd606ed81bd00df0070c070f838981c7c07280397032dc0cbc47180333019c48dc61d01453531af118de0514032901245879e97771a51b8e48200a1205169e8c5f6349323c50a72053a073f81f641f7607e003d2a1e65155486fe46ff237fd0e00870146c301b100d8c0d8f03648369c0db206ec072701ba80df00daf03730401878d888ff44cf2267d130c07b0647f829a9145c0a3f051f026f86f208c7f4248aa3a1165c0640049702ba809b08bdf917504814288029580a280a2a04d3074050922bb57464b012840b2009c745f5c8cf8200a120518bec89e444381110088a0490074b81d38122e0e6e4735af2250d8c0dd606ed81be01c3e0e26038e01ca0200c48c64288029583a0289c7439c2325817d6065202d22164091700c6e42f90d828302436181b1e0e2a0372c5c3845f08ff85352aa0c09b08a2e13592169117be064005970c80d0e708aea245b831b9784e1aea09008b4e42fc018110d5c86b04358a32dc197c0660065b0337c1a4c069c06bf01a400cd23a2f464f214a97a8a05ce0288815246f2c122a09028c5f642c21638163c07f907fb024680c7407a9479d2f4910d8c06d006ed838981c7c05a4452d8877d1a9e86a84354b03f1196e0cba032f019980d1c06ae035e035fc0ce206ba242e91a6090c0040145a7a2fe80828898713068267909c88fe746e322fac17ee8d860302217601b2c05f2042fa31b908e00616059781ed11ef6c4e2193d096b23a3211947ef41130114e88af44238223de06c10010900848163e903d5c1eb40f2a640b1207043be8d4f4354b03f1196e065e03330339c0ce248290269120bd0d8c0d9b06db037580e380491449b81229089008af42120f035082a082e044b120c10a200a2a213884969541a9238200a1b141b5c06e40d77288b9e36437391b9e86e846c301b181b1e0dab06f7038580e2206c506db8e3921d5c401983e00e4e46c3036ac446e23fe090289160249014509006900660f8839391c9e872846c301b100d8c0dab06e301b500d8a429715883c6c82002100543be8d4f4354a3559196e065e033001ab80d742b0d465f81118111e081a442391fb48fc084d254b4acfcc6e7c10050dd286ea46eba36180d880d8f036101b640dac0def038903869c374100509ac84d844b582f7c082886044361217e01b0c0c6e46e3038d80c80e3b6080084804240b1a0c8f240f3e03d00f4918cbe06c60368036d81b9e0ddb037a038981c7c072802688401843be8d4f435421aa50d548d56607e232dc1974065e065f019800d1c06bc034481ae80d0a0cbf23cd224580924048a5586a223c10348847021301094114e3d1e03cb2146013ee84f84617113842754120518be849161e7ae33c629c85a443248516824021205169e8bfa235021b181b3606d006db036fc1b9e0dd606ed81bd00df0070c070f838980e380e3e039401cb88d84465f23a22296c195e100642dc0877d1a9e86a84354a3559196e0cba032f019800d1c06bc034481ae8197e3a2f45fb91d6009228937024521120115e844c0272226180f828f6f428891388295410010902891602490ac35111e081a47b7a211c084c0425045381391130c07c16271027dd795267ae133ec3f911ff04004240b1bf58e30a1df46a7a1aa51aac8cb7032f019800d1c06bc035d032fc8e400a6a451d028f8137c049144cf212481b8c86e55586a36181b1e088f0361036bc1034bc6c447fa211c4d129a820a20051404d3014a91ede899f6271040543e0c100509028c5f633fb1c143a028a6a46378145009a809a61daba124562e6a61d04cfa2cf81b8c9777216d0481452b028fc147c37ea4248aa5a58b96c80e09028c5f636a0ef308dc61d01453531af118de0514032902fd876ae849158b9a5ddc694608ff5c72313808b240adf06c3a2aa90d880dfa153704804240a317d147e0a3e063fadfa909228b2a1901a12488b96048a582fa227e35541205169e8c5f45fd02dac0b700638031c82fdc0be821df635e31a7c0d528a3e032f012450924ac36169e8c5f45ed817b817bc465f8d5304014240a271d09c48a6a580e211300858051402508251c115e88fe42d2211181b56b116530e90b6822308af8240212058d3e08af42260227c138e848a451f167a91028401824021118089004d8424522958126ec0720d8486c846c301b241b8c0e2e8b870bfa03d321f981f8e0fa703a083f3c7a4886c6070301ca0200c056a7cab15e823412f0bc3334f0b47898c67e78bd3ba37cb104004228017e8115e845842240223c781a842604271199d196e068e0357018110ab005f213102ece51a7c8522033001a09b8cc120119be0cfb034011520245413a009d2465e5e13867187952178843bebc311e262353d0d5086a9465b832e80cbc06ae0340833f80d74048042680f18d8c86851a051b0122918dc844802f9022bd136c181208a004004457a4031111f02be08a005fa10d6217c830241205094c094f0923048147ff819580bc421df45df81f911a9e86a84354a3559196e0cba032f019800ccc0cee034301a380d020671067f01ae8197e45eb03d52f1311e7684d00274917ec11fc88ff6305917f90a340a2f083921ef9092408de0248a9c34579236da080084b802130267910348dc6420a810581b0c08af626e22278092441ca20189927044f107286d5a36bd1b0c0d8f0361038a80dca0fff04cf30a60097007be47b5228bc202e12ba207304e81e9221b181b6c45e0047fa36ad1b5e8d8606c781b09f5441205117c45cc0248a24dc147c1072420023ffc1ed4c596028881ef90a548519063728659183404b44417c58887ffab1195f11170d1b8c86e546c30363c0d840daf4d49459f169f0fff22de8ac440902c5b209230fff036ca36d91b0c06c606d58f2240fc8c59d07efb13803fa41005169e8fff22ce2237c08dc07f447efa11940828c4dc4364236180d920dc60717116740fc8bd4616268869c4cfc160600a43ffc11fc8dab46c31136089d01f92130c08de1eb530fbc47f410050e02bc444364810800dcc267e81d4bec62d71089f89d510327a2d0511083518daa27fc4e887ff915e50fb007da43ef017880cac457a5b31b0f488a683eae74bed76a8acec57162b823b1c1d9c076a22a701788af1515647a7c2d392ba2456945af02f5817ae05e22bdb16a962b087f287ff83fdc1ff407650af487aaa2a7076087ff915752d52c5538ab50fff22ab0453d8a9c3fea1ffe07aa43d4c54e83fc01fe8229e1ea60ff007fa0af407a985a7217b0557515310bc513968a8e8a1703ac01e0a28441341ff6514748a6041f002f1114d80a123875629c914d08a7615f5229641d385a7216ca295c2d390b6045348a550a168a650cb67f9144e062948dae9ce2114a5d19514b98a00401a356ac5290d8b44e68a4f35f28a4b35f08a4b06c605fd38bfa292114143f4c178a0e9c17887304c4e78a310b27059f0a41514ac12960bd40ecf078f83e6c1ffd141a87c495e646a7a1aa51aac8cb7032f019800ccc0671065fc509865d032f80d020cff217110bf745f07ce03e88178a274417880b03074e18bec1f0463fade50394513ccaf34e3402d2437190dc886e546c301b181b1e0e4e071301c94773416921a9e8d56465b819800ccc0cbf085f8116160ae044e778304307751411c81d505810ec505810f95074903a6386c83e2c0ea828c8f2a463749879aeec2a582cf4f200840cf55208028481436101b65b70c100509028fff036101b641c543d461e9021b951b1e0daf047f223fd6dc63f7e79cc856510f9107dc0d5c8d5e46afa1ac1817a38551c318c084196e0cba032f032f819ae0cea033c834181a340d4f06b381ae01afc068c034d0355c1acc067c03481127489248531224f216008946c4a142848eee87ff81424777d0f080a1243e20ee93d547acb0a66224bb1260892ac3e287e904e80f530fff027407aaa0e9b0f0887c457ca1ffe052a622e911dc88dec4840777a3b791ddc106f46db30f880d8c3f1e0ee9048147ff812a4094c094f07f781ea90922c3e206db21f911e7686c6791305801e648e3b8395243e2207c30794814c289e09028c5f622422c78163e0eee47f3b117846a40c6e5c0183ded08e42887430a0a5d90a221ed20a241ed20800848045a72f39587f40c6e42f902898190c06450245218a90b300c2f02bb0128116ce8451040d229ec71542aea0900848147ff9105187ee07aa43fa2b56c57c4441a03df228e808e408fe46d5a36180db206de03781108846a40c6e62148327952ec8b2e0249024a8092284a5422608af85a722d3d0c282855028022d9d131ed58a18be863003200321818fe862a461f0a15461b43ffc7aa8c41642a70b0787ff90f883f243ffc1dde8ede43bb3074d8784077461f583bad880ec40811a943ec82890edf85a7a1dc1147409862149a1b180d8a06e41e91a2669171e21a0461f9cfd830b37dd8372a363c6d7d074d878443d2769b158943cb0fff03f223f7d0b0a1fd21b568d86037709d79c018c6ea1e910f50160c077103bd01de070aa3ec6085fc0e8a0632e23485fc65786374353d0d5086a9465b832e80cbc068e034481ae8202e19eb09f543d205830e9ea0f8907c1803c30b9069412051b6c0dcf06ed81be00e180e26071f0c5cc248c23bd09e084690288906c82a743a7835721ac5196e0660065b019a60fc46260358c1489ab9d07de16d41001876412020800848042b2103a9116c08b7075f223bd22c2f39a711a16b8818d06d106d5823fd4cda233a188e09cf870105320803256a1a1d418502ee42d3d182e0611031522df90c28054a057d22b7855542d3d0e2c07181ea302df90a8204b6173504014240a261814741d014535230f80a28049144730f4d90a0088a60378210511b0c096b3a2504ca21a182b38869ac37761b82142408e83ba3805d435a21b8211d00a123c8160f0100b60164120586cc86c606db038980e5010061b6d016957738da5a08028b4f4362837fc0e2c3d461e3b82aad0aacb69642a081509db642d3918d4076a02d5018c45890be4c06b5232dc196c434e48b240019e40877a87c703f681fae0ebe1dd490d1879023baa70aa3ec608b240e882b2109488662b979219b83f5c1d7c0fda0274103a97e2c3c631e9d402d1f260dc2883ee40c648b2402ba17710c15865886360767430482002120185c486c24364236180d920dc6071710c1d116c08b7022e01220790038631e732f5180d5c8d5e465b832e819f6068006a78343884e0099e425c10c310bf4045076a10eaa44c303ab94ab48625853b42f960fbc2dd87ebc259a17ca55f10d5c86b1465b81980196c06691f5e2459085b6fd6e83ee3c801e7321ab91abc8cb7065d033ec0d000d0e2138428583b50b1211fb48d6a435b232dc0cbc0cb606678faf122c842db0ef5425950f9107dc85b28eaf216d103b03b8c1425c3ac459207c4100109008b4e5e732ed300d5c8d5e4358232dc19740cbe033c833ec0d000d1a03530353c1a1c0690213810a15116c08b7022e01018854c858203b121d81855885fa2130011401d5cc297426801b184358c09b46db038980c6004c15da302e9c563c3aa9854e86252150b07e83ab50a943154e0e074f416080ec48760614e83ab9852e8a3a0363429385a72ee310c300b675bbf87569c04099f837201c5835dcbd467011048146db01be01c4c07280535267a80a2004914295224dc0b38051c464b3b3da075245907e923838076f21db9687486c6037c109680ee08a3a0535274050a200514051503b7d192c360a42c83b578200212010a120a0f212ea22dc08b8040603ab23ab984c041fa431281860434885226eeb05fa0228028bc85c503a97e2c3d6761030edf875f03e3881d4bec608b203ba90a1302720a640a670803239390e5087294395236180d8c0d8f0364836ac1b8c06c5038b01b708424422d211b908c01d7c40ea5f630f51822c83d201e320f4e962421ad97a8c065e1e900357c20d21eb283ee3c808457419811ff0b4f610e8f2e8200212018436b863045b8117035dcbd461e90026791d5484b81b44042e875746bb97a8d05f681d491641fa4908587e3c3b7a76da38e703de308187b342d3917b4157c43572f518196e3d2004cf21a001eac84b8322516b8745f0fff18108f399160e86ae430c832dc0c5486b8060d031b90a32df760c548c1a83d116b87d790cb6465fa32dc0cc006ae06ab3f5c829938028299040191c9c87284395236180d8c06c9730b0688035c0de5482e42b387d8c16b878cd06c55c8a4022a0ec1076d1b568d86072741d583b02f4e97228e39e0db886c90395040187a741d828266865402990299c200c865a0657819641c9c8e4f439421ca91b0c06c4036301b241b560dc6037f01b840e1406c5038b01b70159d06e67cc23a7a169cc19746078182018d40c6b03b503c9c1f7e05aa0318818a51ad486b646b7232dc0cbc0cbe065b0333c1abe069604e78d5d880028fce4218045900ef4bd46047faf480133c90327a3304004240305ed116c08b7022e012200ea20eb7076702018080c377644e78f984356a3a7a141c3b5a60b3100c9254c06054303232dc72480d4f465f096b025b307985a73059117ac0bd703c803ee80c0486ae46afa32dc0cbc0cb6035b0273c803807e560b301de16d782d5b144ab596850704591f5dc273c82ba8f0607c30e4980ee28a0e7f2d415781d50a0e1e878f64d7d760cb77d53043020a683ea87e2c15d807752b56c512a0f775e3507e99c5e8e234790011640b5c0f0ac7e92413f20a081db90ee8b43a1dbd4135180c87b18200a2d3d0a740a761ebf2168048d4062c5e7281851c78cf28c60321e867f768474200982b388234411243a883c180f2009cf208da10c00f10b8bd1c4685ae07e920efb427401958790030191dfd21f47cab3ec6217f40c60f110f8607dd0273c1f54a46a032b087c879921ec2169cc10045eb02f5c1d9c09cf0603a1ab90d628cb70330032d80cd20fd75f5e210c00a12402d813909cf204c10268816d03b61a9e966a465b81138d77d03c5196e06660357011617eb8844e2cd50cb606a78faf12590fd7281d487c5443f409fa06a0e15408008b4e422c21138113e3bc1206ba32dc0d5c06055118a2fb81aee8b6743300e26419cd031e08008cb6066fc0c78200232ac2b48ab08035c235dd196e066003330339808b0844e044f8f78840d4e2347db295a4435c235dd196e0660033303399d17c337d19ccb7e1065b819800d5c0d774447043002651027c0a1240a820572f19200ac1099e06ce1d5784c1f8619dc068631b50cef068718da9fa48f5e604e41001090084480495822bd7a840424781b05090797213a47798e1d60bf426ea1d76887e80cd054e02003018d08600866021b1019810348cb6432e232ed197e8cb7065d019780cc00686035701a040d1206ba06ab014240900848145a72f0290a180a1a050d814387ed284e81c3aac19855ba37d01bcf8124511fe88fe43dc21eb9117c08cf046f814086ef604fa5b5a87ca8240212200a1300960800848045a72f38c80a088b6045b81170091008060203014246e8e23be02a8a15410a8c0b67517a8d4fa01e21958169cbee12019232dc1a9e3f134695a1a590cbc0cbe06af835b80c0c860545f702d9d0b82314f18b540381f708e130477d00c22b4886b8435d232dc0cbc0cbb033301a500aa2bfcb0aa13979707104e90f3d3ed95ebca136809d23f491e553ed95c4696b8820030060240414143d0c12050d8496ee498ba3618128cb55e169c8bd605eb83b39225422d8116e045c7ef304e81e9d065646350b4e4607818200c120c6a063581da81e4e0fbf02d5018c4139e3ff24280814a0159c3ff50314a35a91ad686b6465b832e80cbc0cb6066f8356c199e0d5f1d1790bc82180fef47c98ed367fd4843002848f900217e3fbf1f9d05fa028d09bb82848fef07f82bfd6465b232ed196e065e033301a501ab406ae03388116508b085505feb82afc17cc301e73cc12027f90865e0687834ac0aa284005ef2210010838083a02788f6e8200211657c16116208008ccf033881161089c081a582bbde287e7221f8188e3e4c70713e4c779905681fb50b4e5fc4214047f4a8c0f063581da87f541dea196c8cbb4b1d232dc0cbc04690336019c47a4241b21edc8656062d2f34178dc35aa139e0ace05a72fe6517ac0bd7076701de1180ebf5b035724845f5dcfe4d1d5e07715f45a1a3978dcfa967f1c3f8f032b0a73c76fcfc59f5ac1001090088b6045b83a796df0f986080084805f44215907e2884301fbba22d8116e045c024401d441d6e0ece03b502018080cddda7eb63f6647cf81dc5139e1164465b232fd196e06600357035581f1c86567eb90f464aef811404ddc2d397eaa8c0f030401de922c88cb6465b835a80cac18a643d62d3a169c8bd605eb81de1139e3ced22c909cf1f8b03b6c1dce3ec60b5c042fc0ee88eea5fa483b794660fcf20800848042fd0436c229804500457a1120111e048a5e06a1468084c882209b404e8032b012056c1a86ae4358232dc197c0d1a03480f5980ee08a3a1f91014a90edcb43a4363036d80df01d014535232580a28356c0a390510053521be10d8c343a0edd04804295214600a32048a4637216459d6cfb188b24d5ac2004273df894f4545a7410010900bf05445b022dc09100ece03b503a796df00478466dae16c75f4fbd87dcc8c6b03bd2fbf5196c8cb71e9bbd9387ed2f61c7d788666465b8337c7a6ef8be169c8bd605eb818d80ef08c07435721ac5196e0660065b0337c0cd23ebb5d17814103d94fb350a503ecc428201eb9f6d432d9197e8cb7033001a500d5c0d5654af07b25c468fb3d196e066603570e8bd0c0c8ce65bf0817c88ecc337c0d70f6567d7c07711f6303ba974b23ebc4ad23d94865b232ed197ea3b6465b819780cc006ae47833ea57d4d04a50923396908010d5f4358a19780cc00cdb0334be9c82402f64d196e0cdf035c056907d5286b149b401980091486692ba53c680c0b0e2a0372bd209f45be9a83472347d0d208cb7032f032f8196c0cdb0334023d97ce023de169cbd93465b832d80d7015a411750f68818b488f6447baf9c12bbc85c10320a945824022868b5fced81a1d4f5dc7cd884804286028681d5e077144e781958141c052a43472347d0d208cb7032f032f8196c0cdb0334045903c6888f745670100108b28458420c94e58200212017cbe88b6045b83b380ed40e9e5b7c0273df30c15a5c80c28387b4411e67c968a0e03bd01de01dce3e095ef88f9550d8c06c57c2d06f80713044250b4a8481462fae95122488ca634e504e91e7f0b4e5f172303c0c100c6a02d5018c40ef489cf1f1ea4591196c8cb706b50c5785670f64d196e0cb6066f887fd18ae8d6b435b232e80cbc0d5b06678e8bc5f34e3987b742d397c1e8bd605eb83ee80ef089cf1f0a8f8907c3c1f960ad20c0746afa639d0cbc12ab31e107f0432b055646db48f564363013a07a7e3b6076751164465b232dc0d5c0fd742b40c079ef803b9c139e06567c15083671673e027c113cff0ee93d0f0775215a071dc3b5d0aef3a2f82180f43c217e07744775215a07900062c4775a97386db487764363079b81bfe07161ea33c778274876e9ef2a273deb8410050d8a06e406ff81c5870b204145ea30f39c2674273def1cf38840d4f77dedf4120109148ace20d504004240219587b443cdf047ba23d9083208bf1edfa32dc19be0d4f02452127008ac8cce4667a19a10cd28cba032f032f80cc0068c035b01a400d620c5a4316286553dd6289e159cf64e0cac3d8102002f43c1034bda2047ba23d908d008d61e6f8f6b9196e066603350f6684634120119be0d1a02452249c7b348ccf433421978197c06b603481ae883362337943280cb70330035bc18b4a18e40a50400424022498117e14e508ad3a2f5c2715de8200212010ccc066c022ca116111ee88f6449301064109e049c2185066c466da32dc0cbc0cdf0667ba2f8567011402298116208028b4f429c814e80aa83e9e09d204e81e550751078301e401e4e0edb44e78f475eb7c1959eb741959eb6cf43c8b243bf97a1e116479bf08de047f2561c4fdc283c3b84f5507754f57d0aca3c801e6483b7d0a103d6e1eee85081dd505564555af561084405cc76d904015ea68266d10bc105279cc856510f901ab944a48c5a465bbd2685a7af5180aac8aab44cda2a18176e2dfa52942d3e0800842404270ac7820021060082c2aea0d8a86c61d2a24491147e6a166db486c60362b79282820f6e8240a29a933d4049142ce04a586b5a32e819de0d0e6ae704fa421504c085230281c0a0c04dc4ac284c1830c030b902941b140dc807167a41046011ef099e5c78099f851d15a085070edb82828738876783b588034100511fca895042d84c982a82e25d1da418504fbc145026b4e26874f416283e4cf42c169c8cbf490f160485a7232d9197e8cb7033001ab81ad40d560316231693dd605c123e53cec1dd5058a0f9106560abe21ab91abc8d5f465b832e80cbc0cb606b38359819b606b608c5818b12ae4316a730c301e159ee60a130c0a3a09fd05e80285062e842f0aab82b2b60d82b2b5658ab50d4f8567ba1d82b302a382a84e30c47b4f32077680c5a4f110306818dca1a6435d235dd196e065e0330019b019760ce671cd0b4e42d8816c80e98076a16242f3203bd4a6d462d435a91ade8cb70330032d819bc871a09008d6a46b5a1ad91ade8cb7065d019780cc00cdf068301a201af40d1f066f0f2a418dc85190617014a90a22048a4234811e5700813ea09008c1a0289017c80c8c85914f6d0bfa02740e0e114b60caf0803239391c9e87284394a36180d8806c606c7837181bb4071e036281c5879121aee43740b13417ee38f022a1087e0e63050968750481462fa36d81c4c106f42c702c785a341425e34c2d391ad486b6465b819781a9e06b806af8e1ec302c1005169e85565b618aab886f0453021b611647899116408b10cb7065b116482548142447f48ba8b904ee8dc1c4353c0d7088c60cac0506780f0fd7032b0f0b478623c4c5e1a0100108a005fa0457a1058781a884e02130f050137484d0467da33f9196e065e035701aa443be18160900845848358226c0914bbc108350877c9afc1005169e86fe438021c051b0c0d8f036481b081c540daf03730105111fc885b14a5099e8b5c232fd2d6a437a0ccc914c465b8353d0efc19c5784e436e18be8f07078d01e513d8c459d0efc19680fd43c1c473d01d680f880f9e03e901dc90952ef761fb60eea475f81e201d0c0faa03f6012a5def41a050d048cba0330034bc1a7c0aae4c410400440d2591c21d488c51db4227c089c430a08008b4e5df00ef6408b284585df60227c089c3bc10b068efcd17dc223145b3a59e41abe881a432f019f0abcc10010c0aa3b606afa20690cbc041a416706b8435ca1ae9196e0cba032f033b819ee067a065d81aa42c1ae8a60cccb837706b0a16779d07880775228581f1eef3a08b0848048358226c7782160d0b0d04d7d20d4122a10fc04e8563f087e1dd48e0a1563c37d01c4a0ae180d8c08fe447fa1c301c3e0e264d0b0400424021aa51aac865e0330019c4197e048a4835081a82452112509385a461a9e86a946ab232dc0cbc06600336019c4197ee39a1ffe04e91e7704e91e6d04005dcb0b4e83ea21df8274877c82990299c200c8e4e4394236180d8c06fe766f0b3702ce382c862fa31790c5c8c1f2b2305360537029bc0808080f05adbb61862fa1960195c31fe29ca23be0d5c8d5f465b819780d7006b667e104805d2e0edd16f9885f80302a1ab90d6086b1465b832f80cc0069c0348019a40ac084594327167b863721ae1196e066603570116521ee181a0a10a2566dbe2dfa0b043eba0cbc1b0274a6ba59066fa32dc0ccc06ae022ca1121d2b4ed7ddac4e984200ced5009d01e9219be9cb2465b9ac4850702c189504ecd83ea412051b6ce1b676a21f52746284500d78069c9da7bb36826809ba8274879882f10e0e1c2e41a711a748cb7065d01ab80d72ecce09028fff059702cd90b4889372ad9059a588b0a0e02f135da862fa38980e5063d61bfeecde0a5493f12287385935dd3a9742180ea6dd98c18154ace181a188e06561d4fa153809943b07434ca1a691a6c8cb7065d0197819be0d06034e01ae0198c0d1e06b5819e01a1e3a31021d21e91141c0798462fad0e9096806c6037c01ca074ce0c6e4320031fd147e0a6a47afa1440432c88ee43a507985d5f232dc0cc406660357010e975e43af443382339919740660069d035dc746207a45a1d21b19d3ac120175ce122a089008af422801e91687486c606db0373c1bb60e26071f3aa68240a24dc113e3ad103d22d0e9757486c6034f236d80df00cbe0248a19d80a280a6a4517028fc147437ea43dca2cb9c04c17e87462851a0302234e91a76869e469f217c81974065e065f019800d720cf6036081a0818dc92cd51d30cdf034e0e8c40f4884804240ad0e90d8c0db606e78376c0df00e26071f0ea9809148937044f812450ac285140597029a9147edfaa09028492022401245156c8a3e02c8359487d3210e40bc4385c1dcd3a9207d3210e42e1a3b9a74b207985d47a16007522854e43c30fa642f13a1d9d4483e9974be05e21d29a575054fc10050900ba63465b819980d320458422ca227c08a0044803d2212290ce08cba069d0e9d50d8c06c51d30b43a8240a317d1b6c06f803940e99c18dc864002f9031fd0ab48a3f02c80e960535432580c6037ea45972c45866f8e97dd29c10f0087c10520a0a3d7e09b08bdf0c09089f022c25705c39ce7b82404a5240a2812460c0cb7cc48df3805224904805cf4212010ccc8cce4334232dc19740cbe034e01ae00d3406900ad20e8f009148448055b224ac0b22052a463721939622c1201113e387342b0a17c8127e055a4322852a825485939b68c36b9c73c11400bf4158a08008480422c21165111e04482d550997420022d3908b2b428182b0de8d083405a812d5040045a722558ec6c1001169cba0e429b029b80f840551434a232dc0d7015a404e7ba0f82f9019082ad4e62cab5c1001169c8fff1cc5212a812ac09570256025681cce075003a901e040f04078403c603c6d1e3e0f2605ab816b82bea09cf1cca8e6ed0cb439e55cf8a14103bf42fe81db484a9728d06b846bba32dc0cc0066606730116508b084482b5539da076d212a4163638284363036d80df0070c07130e631c54c2fe80f1285891ce2041bc7180071603920418018bcb820031721840183e0f16430a057001dfe846c047b29569226a19b20db28db6436e236180d8c06c9072381c580e54e21a0cac39ad452d041bd095206da46db23b690d8806c6050706d110de20dde7341398f452d840191c9e8728436201b180de20dde0ca006b901db49b4443bf2275c32ea1cbf4f0a83bfd130c1cfd44fda1850119e5aea0a0205310299014280cac0509731b19400d720763476d4e3143c4c959d1c743ffc7304076507cbb8bd890886ae86d581b71c73c2cb9bf5412010994391342860286c1d5e048406330273dcbc413a47974e5990be20a771cb8a42fd0cac158a196d040042a8a1a511a568cb7032f032d8199e0459422c2223caf84e54d087239624294391882002e24d0d288d2b434b232dc0cbc0cbe065b0333c0cdc113e422ca23d9111e5396169cb948485fa32d9197e8cb7033001ab81aac0b67432b22e398a781959c9c42c6c705086c606db01be01c0c070c07130e2a50d9086c90717041800ad4590a169cb92402a8a15410a7821f20316231690ba40b6746a7a32dc0cd40cee034301ac808c404b425091ab51c7387c885a721a511a568696465b81978197c0d4f06af835b816ce92080c0b0b4e5c49a1a5143de34ae2b50401a080084805c5ea1168116c08b7022e0397c0ea20758075b83b1c1d9e0ed60403010187200847404e7b717874f212a40a12389b4d5aa1b090d8a8d86036301c080e50100605fd01d810b14e2fa15f43ebe0802b807169f05f16ac90bfa183105f485fd01385138e84c417ef058a707308f65c6f88f78200a120511fc88ff5336b82982002120108c00461241d048146db0373c1bb606f803860387c1c4c0e3e1c65ae33809228a3e44d30481448b01451acc4317d6fd485a44637828fc701c165a0d8a95a87145040042402235c8fac1b181c0c056a6db5040044e78e234217e38b21c420e2710aa28550429e010a440d456910d708cb7033301a5008b2855044479100820d05c58200a1205356a38941833023f94cdadb860d8486c846c301b241c8e0e2e710d384c08b1377642c507609584217c11e6410010aa2a3a70aa10b1b55bb040045a7215450aa08a77029e387891e6217c81976abd951db219780bec91a20b12106070570b4e434a234ad471c8cb7032f0353c0d700d5f0303217c40be48c9e151ce1d2158c859a18dd30666d0305462071069c035c031b90b3405f8158d266d082929490923040042402102408140440022081224139ee10a164e8efe0d108689465b832e80d5c06a8035ca2329833367e832f0357db06c2d3d6e128bcf02e605568333219a5196e066006a781ae00d6288ca0be437a818dd06664667a19a52bbc8cb7032f019801a9e0d2b0358a3d18457a19990cd28cb703300353c0d7006b1446738380e6137ab11ff30666a130cb7035c15a483332333d0cd28cb7032f019801a9e067c035896a89c02849183172e09862f41191b70c1b14356aac86169e8c5f43080307c16fc8c3718ff0b4f438b01c900c5c8c5e461d1061824021ab90d608cb7065f0337c0d3806900245214a9127e049e0ac3051414d50480466f833a80914846909413688133d0987026236848d558c5f827604ea9bfcb80196ad90068617089490c54a8e6547e0df556fb889da0a5537e8029521201169c8c2e03152a3f0091485110275018396f1299ee42d4023582604de41147c7406169cb6ab04cb288bd080089964abcb6b6866fade75196e05f1356105f85729040042402de5509f2842a049d82bac46dc100109d43795427ca10a846dc1b651b6c8d86036337ae820021201169c8a6e053783ad80bf006054357232dc19be069c0245216682b0440191c9c87284395236180d8c06c906d581b7011feb7ab1f57040044fbaac3d1134042608b10dc6072381c5956a4120544520464092306694b2ba19800bec06b10c0b0400531325ae031b6130a55ba377911fd0b4e466fa19c5196e065e035701aa511cc227c563c146427d41b180d8a6ad61b5c0dff6dbd0481462fa36d81c4c07280248a562c2d242d39185c0519027d21a21196e06ae06b5018190b8218aa20b4851206af26594169cb77213bd0481446f044d12b34273dbb8c19e40d1004c009f105c409e10b4f5bae03a796df0375d4533840194c008e4e439422dfc141c0d860363037180e2c0b7e48ad212c03f1e1d5a6e8edd4a09943755432a040195ab60762527c35659ba38dd450a50370a4c01370a1300229382b4886b8465b81d5919dc0686025a1ff885a7216a009940ace032b0dc58602c0ebb475f2595c0be2060643572357d196e065e033c81a20198e0cdb12c7a11d00874371f1b850c1986d02aadd047fa23f90ec0b6ec42328185057b0847007572956909f48a2f098104584226011401d5484e812ab255e82fd0114026f410e5b7dc10c06ddc8d5f432f0336c1a560478074f221f81d768551453b8ebe82748ea78200a2d3d0d8a06e406ff81c5816fc971142f282aad152e0bb7020a2108826743a7908f0b6f7429436bf83362336d0cdc8cb7032f032f81a9e0d5f034b2a578303217c475f410050902a6721324299400d8c08fe447fa36d808c804650248a11b820a42a5c20a4daf011fe88fe423234168240a317d1b6c0e260394044250b4a8b2702ca36b79b5e012052d68169f1b5ca23fd11fc86c606db03898221285a5424c02518248c1528152c0b7e454304148ad221ae1250c875608028877043d8414838b01c91b5a44428248c25d840d418685b3c2d3d6d582648462f22aad0aac85da05cb0b7e8b0f8b4f82002219c10dc206a17760bbf11760da581f560b4e43c481fc016ce8d4f435423559196e0cba0330019b00d120cbf6d290eeb42c107ee8200212011d0e368c445b811701d5ca54409f10eeb43de21fb908d878d208028b4f4263013144e2a2dfa0cc00cbf22c935090567367e8c878481832b0d5c56cc0367743c081f156cc21f2a08008b4e5b332255812ae04ac04ad01cc80ea00f1e03c902d5c0f0c8f1642c086b91149e6b4e6bb8b66304e7b65d87d3216047d741605aee498786bbab6111b5d04014240ad8086b380491436ca1b691b6c86dc46c301b100d8c06c906d5837b80e040711036a037680dec0e1e036281ca811fe88fe5aee811946be035f2080f8105151d008571b1601f851f8c87b147bb218646c320a6a462facc5545d40a2a0315231fd18340c9661c5058103a281d881ece87e95b0c8d890663829aa18be8bfa1b0c829a914540c7f42b5016952d880652027207a899bd8148564060c9602d22c3890b2005126c1d06c60703056b48924d8280c0c860542f92352835723579196e0cba035c035e818dc85f25c7b048142828281c6bdc04915114a1b18629c8a561af3274050f628f5b42c08237863343d9e1f9c85810fed07e542c08fea836ca36d91b0c06c606d5823fd08ca101f1eb7222958a721b180de80e261aef01e710b021e6a0b38c96220a610066b0a358d6b91040045a7214d814dc07c207db83e99153ca38e434a234ad0d2c8cb7032f032f80d700d5f06b71a51820022d396b26b5b2429b029b80f840fb7054f21a510d2c8cb7065f01a700d700d6e062d218b11ebe8c1a1622a19306374d65d1f3409cf0200a12051f1cb59c0248a1b651b6c8d860363036ac0d8a08ff447f211940828901f023881ee160d21f2a17f42229436303818d62cc80c5354273dac443df92e403faa44d216920f8a07e507d303aec0f6289cf60470a4f028281eb84ede8f5f020029acd100cc062169c85b10607818200e98076a07e7218a50d6c8d6e432f032f8199e0d5f034b0273c31dca6060c0b0f6e5a1d840083b001fc86a62078904e7b569849b84918212810984fbc1f206ac6300707d5a97792e725d782f9294596adb56185bf8b7e8200a12056a6a8d8606d5838580e2208fe446f811c808e2049146db21b180d8a0414420a83eac08008b4e43f801f891d0e07bc47b321fa167dc8640117508d4856100605440d21ab9151c0cb706a781ab00d703418063722d9d185c0c1b0c550481436c81b786a441246149e05050503865000f5c0f5f0240ad43d0d8c0db606df812456a443007125a07b18200a2d3d11be059c047f2a3551b568d86037e01c100e120722056b82bed0bb43511442d0a9a8252a43118bc436b811fcb50a5803a11c87adc92d13b7c10010900854e1a33a2058102e08b7022e012201d9c076a032b093e0159c07604200a120518be89cf075f287c8604234c9436301b141b5c2229047fa23f909228465036ca1b690db88756480f810511b0c06c4036483ab908e2085b042b837b80e220dda070f01ca86920076247552186466f6337a4272218a914d48a2a05f58306818fe8605464b296a8240a317d1b3606d006db036fc1b9e0dd606ed81bd00df0070c0713038f80e50072e0248ac5390a200a561a4003ab969200eaa513485ddc0b488649063fa3258694608fe446f81d590ec48619031523069871436ad0dac8daf46c301b101b1e06c2037e01c100e120e2a03910383c1c5e0720037281c006364056c623d0b4e47ff817e808a00a2f0302a1ab9196e068003440991509f48ba6030c830b8160e91a618be9015046f023f91b5686d646d7a36180d880d8f036101bb80de007040384838a80e440e0f071781c006364056c186c8c37c636a31fe169cb42442d8816c8181e060903a6016a80cac0ace03f92273c686a04004240ab1211ad48d6b435b235b9196e0cba032f032f8196c0cef06870333c1abe0cfa0302a2fac0bf407ac5a1a23cfd68500f6e5a1d21b181b6c049158a72144043c6277e169e86e4038b06bb9589a869e0a0a3dba0f809015051d026181334902543630373c1bb606f8027124574535410014c4c96b804bb165299ff844910d8c06c506d3036a81b5c0dfb06ff823fd11fcb41668170618025f05d48200a120508ca2229020a21245085c06d942aa2361815be87026812233a1b0c7a620802881b021085c440aa88a9b446f811c84d129ef02dbf04014240a1590640408ff447f2233c67d888df0238812451b6c86c6036289c3420a431b9185c18aa18be859633cd332259bd2ceb067a0221219e98100509028c5f59dd2128808dc29155491a29a90c900dee46f7a36180d8806c206cd010514428042009b30481446f028e8938429580802848159df0cee9128c046e19d7a36180d8406d9020a2108035dc86c6037c01c301c4c99b6090288de04c306c9c248c100509028491436ca1b691b0c06c4036881b50119c881b11cf0e160388b17082f906468200a1194672e846e19862105115be06c246c3a1b211b0c06c40364837180dfc0dfa071702d3d589a0b7e454dac368200a1205092286d9436d236d91b6e86dc46c301b100d8c0d8f0364837181bdc0711036a037681c3c06c5080f81ba00e54041454740215c66f6115f14d5336918bf0481462facd9d6638314e0248a1b650db486dc46c301b100d920dee0388838780e540a6a451f8c80cc7ac1205169e8c5f45fd0cd15128c04a202508cd39649e05a44388a1c491b0c06c406e701bb01c760de70268813850a2c89c742ec831bc5fbc2d3d18be8bfa05352a4551bdc8c6f06c3037390fcc100509028bfa0248a1b650db48db746c301b101b1e0dc606f7038580e220d9f036a037680dec0e1e038f01ba009a233270535228e8147e08e7442b8a511589a2fde18be8a56188b0c0712b3c1692139e314a18e10c92514ac330964eb0c5f598aa88a5661886c6032481bd028b41205092286d9436d236180d880de603888387993241205128c25454453048145150cad108ca32eb198001245445286c65293040145a7a1b651b6c8db746c301b181b1e06fe0707038fc0d8a0705038b010510ad8042e183e82aa90ae28b8e0c2504014240a317d167c0adf1967012450db286da46db21b711b0c06c4036301b240dfc071e07230396c0d8a101f03950105118fe842e195c82aa9194e91310c45040145a7a237808dc2229420a21b180d848d87471f01cb83a028d86036201bf81c8c32b90653a18890bb4113115550b4f45fd017f1226205d8155504014240a2d3d17f43297588b238591c2e870c470d236180d8806c606c781b641b9c06fc06ff036980d9c0dd7071d0124509a408ce510a011b80840042164fd04014240a2d3d17f4327a44a3011b8529285a4436301c450e2486c506fd837fc1b0c06c4020a237380dd40e37020f01080084204d204d7a17d10b6805c6620704814248a1b651b0c06d152970481462fac980092286d9436d236180d880de6070b01c441c3c3264188b016910b3c8c6f0a2d0c5f428b231bc164e56e20902894602370c95d445286c6037a0389831e8145a0802b24f02d221c451c4c8d86036301b0991e4317d0c923116428b2386d0d9237aa0802848151090c8ec14d48dee437c236180d8c06c2036c8124508dc26f108290481462fa28b809440491436ca1b691b6e86dc46c301b101b1e06c9036601b440e220e36070f01ba00e5404d21901816910b20306803cf03cb852968b27063fa5584192c065618132c855642c30e21e6d05121e5732055871217c80c0c86ae46af232dc19740d060344035e80c8c8628060d0189441a23d6e61b885050f65267918bf0481462fa36ad0dac8dae46d7a36180d8806c606c781b081b3c06d9036f037380dd806ee037801bf00e0807090715038ec0e440e4e072d036680dd40de707078385c1c5e0e37039001be01c4c06e5038001245126e31b202b60273c639e291545352a48d147c064802690c1b58e3c144014ac31c5188b016915292a2690515039a86382c5de6252314a18dfa1cc80f0206566029048058bba12240e920742432b0c3641cd4b0df0e80aa525192c059061f1040145a7a317d11be059c02d22c605629c8b270c80031fd4c46b1914bbb8105108ca054218cc82df94690915c044bac65d171c267e187ca1462262054a15550b4f45bf28d2112de09ab05e78b9a8200a2d3d09a40454440d89b41152c0896030f02bed16fc8ada055522e3c0b8c09af0a2d0c5f456b8a355622c0596457da29a918de054a051d862182b60273c62ac316f451f089a414d4b1160b490c5f42690c52862c4291545352a48d14760648183681e7862448a070f2d0b4e452b0c4580b488b2e059d0275c2e823029189121414140e3d6e6252314a18a72295862988f9a1851a14143d74a455164ea48e0a200a56629306565cbf048045a72c4ed17ac0bd707eba3d59180e90db022801ac509148660022418979891214a018beb0d9186f831fd5292b11e464b02ce80b20084702370c3e0094a8f4e4226017e8c4fc317d147c22690bbb829a90b488649623d30784288029586146c46e080284144232b109832b0c454622c294945150f3793310c5f8200a317d61b230df063faa525192c0b3a02c80c4092eee041442a102b9d0c248b4f42da02e3815362aaa61d4b0f807a72c2f10bf40450046f0627d094a884708a90b4f5871217c80c0c86ae46af232dc19740d7a03232305c40a48ae745cdac67986e2c39018dc86b8465b81a38295417c824fc181a18dc86b85298a280862fa323c0c922b9a1e9c85fa093f06058200a2d3d18be846504eb8105108dc30b2028b231bc0c800c8f032485d040b4885714597089a40a820b7e45cd8c304616c30ba0fd330bc5140031b90a320a360f450f7745178f4e985b03ddd1e9c86195b9522800637286fc46a4a39a08028bfa05150740535bea949459d0229810b4042c056f82aa913f611310311278b8200a12011434050e03e523e390cac21f203e423cb93a02b08d459d011940828846e0252a1130114c15df07a3246f8302c28a860fa040145a7a2b9d182e06124315216d0171c0614030c82aa90f708a9b4217285185a7a1508154e054115af8b7e8240a317d522a8a6a5491a129032000a3e0324013481e6e84015541a26b9107c225a43e45c825506970e112d0481448b012480cacc13e169e85c602e5099f847fa1b591b5c86c40363036ec1c4c19ea126d10bf2ba50b4e55e4298992d7004bc04cba12c85b3c120518beb00b4497812680a280a2b047fa36ad0dac8dae46d7a1b611b0c06c403630363c0d9207040715039381b760df6070781c801c4c06e50393031fd603e8c5f5811267a80b48856c0328099c85dfc3cde17ac05ec08278f56875383cad0a0a22ea53670fff1e7706a251740d4687ff8c06d33d43cee448e10060ad8300c1e6f050553670ece075da1d590a0a93de08008b4e44ab0255c0958095a03a803c78cb0cab516e44af1157862ef81802af5683f7216043f14be8c0ec007f007438bf201e2c0fae03e501fd8139e0ace0240abfc1093008ff46d5a36b91b0c06c6072701be17d441205169e8c5f45fd0bf385f320a6a46f7237bd0df086f946c301b100d8c06c906d381b641b9c06ec038701ba81c6e0dae038a0a25411fe88fe42d22239d125c059e4329031bc32c8bdb618be8e4e547da36181bdc07114cf1078903e403eac0fe409cf0567012055f522fb6424c023fd1b568dae46c301b181c9c06f817b58a6a935921b181b5c08ff44638407c1ecc87bc4281018645f4e8c1a1175062a83202fa797cc8a6a83f42b725185e0616466d046402ca023fd1b568dae46c301b180e1c0e2613a6a6b28240abdac11fe88c7024c01190125c076003f80be141d0e0c5f57c3228fc18fe864003f721ef10c32b7265efc1fba18be901f428f01b1818fe8e1f0713274d83de218645ef486405b930b4f462fa2fe818fe8ca602d221c450e248d860362037380dd40e37026905b9079bc120518be8dab436b236b91b0c06c40363037380e1c06ea071b838984e9a0c7f5359228fc0932059402690aa0c79bc100509028b4f47ff83fdc1ff40e8f03b283c6c1f2e07da03fa216040fc88fdf4232023fd1b5686d646d7236180d8806c60361037380ddc07040715039380d9406ea0707838dc0e400e57037c015b014d48a2e07eb215945e48041442a1015c915ce8499059582119172e184a139e048045a7a317d1ffe2f0a428f011c014740c7f43d52190016562c86086d82df909148b9b02640275c450027ac4637218500bf2059952d90481462fa3ffc0f7c8619177da31bc147e04d2177f2126455063cee0ae48ae642a08612862fa31fd0c80a5da08028fff05750af885ab62e2b4238811c85d302e9d05352bb841ff40f1b07cb81f685dca0414530f0fdf87ff8273c5d8885651fad0c5f5764a231c11fe86d646d721b100d8c0dbb0707838985916aed045950165018fe86515d210401449b21691107e0af702bc015c97484317d58622d02463fa2ca96924317d1ffe08c7047fa36ad0dac8daf46c301b101b1e0deb0391036ec1c1e0e57037281c005d5207aa4290a32580ca22e5e42a702c1d0d44aace1a8d0c5f47ff828fc18feaea0171e2b598126c8b2b1fbf0fff07efab5856d8c1be1585e86c60463836b847fc1c091c0c8d86036301b080db20dae134488ff8ccdab9d018be8bfa063fab409165408c7047fa1b591b5c8daf436201b181b1e0dbb071b81c801cae0e260380024d90b48844a057b0b0f417d40c260c950c5f4637828fc586288c7047fa36ad1b5c8daf46c301b181b1e06e0038201c244d6486e50ad821528154c04c9133d135d0f490481462fab8f118de0a3f1618a231c11fe8dab436b236b91b0c06c40363037380dd40e3702690b0555280a6b242b2012640b282a8303e401fc00fe40f4f427301e241f5615e20f350c1a0c8d0fff16812231c11fe86d646d7236bd0d8806c606c7836ec1c1e0e57070301b9459162db11fbf0bfa047f236ad0dac8dae46d7a36180d8806c606c7836781b9c06ec0377037ac0e080709038701c881b760df6070781c801cae06f80703038980dca07000535228b85b8ea94042b20b7ac5c0c2e000ad50c5f4637832984d64857e42ca0ad78200a2d3d18be8c7f568122ca8103608c70453824d9107e044a041f013445bd82c3d055522df9175c0baa59130aa6133f040145a7a317d17f406140328831fd0c800b2a02d222cb815de057a16eba231c126c883f02b522aa9587a6d2a5a540b4f56e401f200fe007f21682a2d3d0b680621451d03d3d09cc05fa52d929760fd1046444890b4f462fa3ffc1fee0ffa074781d941e360f9703ed0b6a00fc88fdf42320b6d50ca20c7f4595ad0687ff8b6c5147e2c0b0f55040145a7a317d18fead024595824d9590c083e2ae7054e16bc8b6905862b40a18be841504638b67815fe8ca61677040045a7a3ffc0a940b7e45bf8b5fd192c0a3f028f01ea90f7c84e6050382c1d0d448d47465b81980196c0cdf035c058a11ade081a4839231b90c30097b031523069312c317d18fe8b3b02bf22b5d1656b21a18be8fff030a0194418fe864016ab2231c5ac20ad707eb2b59d0a94062142b28a5d9147404e60f550b3b15f70401441f04568133489fa0c430b4f45958b2180a840b7e42a52d118727299111b0c047106d588fe8200a2d3d17f42d37047f236ad0dac8dae46d7a36180d8806c606c781b080e08070903870383c1c0c0700020a22a5816760afb456ba119016562c8605bf22eac15ac2aae080284710239010510d848d8746c301b101b8c06f6072301485589a188616542d101692023f90daca1c15a430401423882bdd5c9c1005169e8dab436b236bd1b0c06c406c781b081bec0700020a22a58587a0b7e42a202eac55542d3d08c808ff436b236bd0d880d8f07078395c0dca2c8605bf22eac176c267a08028c5f47ff8b18811fc8dab436b236b91b5e8d86036201b181b1e06c206cb036781bd607090387039381b760e0f072b838181c4c06e503800105118fe864016630b34516542c8b42d221538152c0b2e15f4a1190160e8936435123519088c0cb7032f01a700d70b33a1ffe0ffa03ed2cb994a021590588a2cb9463581d300ed409cf561b0b4e47ff82f5817ae0ff754a02b22d0ac8054e03012357d0cbc0d46160f040045a723ffc595289570256025680f020f1b5645a1538139e0b074ca001a89196e7446169c8b4f47ff8b2591f2e8b2a14a02b22d0ac8054e054b0b0f416fc8f8e45cd8273c160e86a248958d4685a7a3ffc59082c8b07efa119016562c8605bf2153016762bfe17f4056a528109c60290a275d3d6445980c2215d21ffe054e054b0afa515fe8b2b0583a1a891a8c8cb7032f01ae01abe0c6e563423ffc14742c7003d521399635c2d3d587a0b7e44550132042fc3ffc0f54a9ab20b12c660a43054116fd0b4f459dab0f4589a2dfa08028481462fa3ffc08e20414532201b090d8aa61e063fa36180d8c0dab037d01bf80e220e56047fa126058983f7e098840b20b489109457b0b0e15eac2d39181e06080c55040045a7229b814de07c207db81f7843781582169e9166055522e380b8c86f6586a916605e78aaa85a7a2df90a8805e515550c5f4328ac2c8200a37b920561be208028c5f5605023f91b568dae46c301b180d840704038481be01c4c04144535228fc194c057e457fa2b5d152c2c1542ca05a487ff83fdc1ff40e8f03b283c6c1f2e07da03d521f9109cc454a0802848147ff811c4082886c2530f0361857f68dab038882bd811fe849802d20fdf8200a317d57d28d8606d5837b811fc8a6a42388329808288d8746c7298780d880d8f038501c18ad7410050d84070403848105115ae047115fd0e2a438b238b91b0c06c60364836ac1b6c06c84d4b1661169d0401420a298d158cc100517f4056a43812381d1b0c0d8f036101c381c4e0414511505a48363101f820025ae0103484b1132f2ac95589aae7d118e08ff46d5a1b591b5c86d846c301b100d8c06c90387038a81c9c0e57037c038181c4c072605352a5015754ab30461baba085a7a317d18fe8b2a15d20ae885bf4307821aa192a4e9a8c3a133915ad862faad1c57328c6f1598230dd49c4ad69572cadea113e587657008b2a57210b2f51cd041442d2243983614ae2108e210e502f20ad7d0b488d8f0388059e8200a10510d8486c846c301b241b8c0e4756290c5f557c231fd08c80e4e52ab88ff8200a317d11fc8dab46d721b611b0c06c6036481b080e0807090387039381c4c0726020a231fd165405a442cf230e856c28c5b460f8ad7861d0153057f410051b1c06e5020a226384cf42d3d16fcaaee4715238ad0e2c8e2e4595036180d8806c60364836ac0e220e1e06db01b2011fea8ea11fd0b4f42da0acc055dc8c1e05950acfc51f2316e560810d50325256dc1cac8e574396236180d8806c6036c81c880dac2895158308ff8240a317d18de290243288194014d486f8437ca1b180d920dae038a023fd093016920dc8071656130a6a46f721be11b0c06c607152b0a836121b211b0c06c906e3038b956a43ffc55bc84641fbf28e8133d0cf60345228182402333c0ce2a4960dc8072455a90cbb51cb23b6847f29a24623410051c8e872646c301b240d840722036c0105111fc847102380c4685a7a317d18feaaee472721ca10b680d860363038fcb8ec100518be8c7f47272393d0e508d86036201b181b560e4603628407c4b1888fe52d88c46847fa36ad1b5e86d846c30363c0d920e2a037281c98169e906012a5018b9133c8bb616fd0cb7032f0353c0d700d5f21690fff14d4823fd1b5686d646d7236bd1b0c06c403630363c0d840dce0715039381b7606ea0707838dc1cae06f8071301b9414d48a2e154aa293c0a0a0f6a54a021590140e0505155101eb81edc194007b583d7d54f4317d16540c7f428f0f5b849b21d584d6629944200a2d3d107c15680f63054a15fd040045a723ffc550c895604ab812b012b4073203a801e041e368f1e03c902d5cd724a9f0535a0fff54fb0b4f462fa2fe809b084d6432416e294e70f6a94a021590139e040045a72a9bd0a6c0a6f073d83ad80f840fb703ef2a0585a72a961181e0609063581d300ed4063110ffa316917be0d6a46b5a1ad9196e0cba032f032d80d180ccf079faa7c0144ea6c254aca92647a2181a1f342a4f135923e3943e40c5a54ee87ae862fa2ca818fe8a3f02690a8307974100109008b4e5518a2f5c0bd807490767055f10d5c86b1465b81980196c0cdf034e019a41fae848a444f822bd0ac484584447a9a385a72317d54528b2a063fa325848d285a853310b4e449b216914d6484460597019003964294542d404a9848d29d0f465b834b80d382a1103a102ab809008ebe0245217e0113e2b1a1ffe05f1030323579197455e209028b4f45fd02ca8093229e44b7104d683ea2a8090b283eae090089365359211180c801cb202452a7d917be064a460b8a7cc62d41819156e92c31abd06b6432f0333d492410010802a9e4049b211180894041444238206908b2882e041799688240a317d16540499063fa1361147e134a169c8b4f460b8306c0c9487c845ef815d10c0c9166035722df9196e0b9b22a329b547050fff07fb83fe80eca0f9703ed0273c1ffe29b346b521ad9196e065e06a78357c0c0c860554dda17c47eb4317d1ffe2945485501900222c1eaa18340c1b528b0c5a43162306d471c1ad90cbc0d1f0a55056414a003ffc0ad03f5a09028fff04638126008c829a21fbf084e1035078903f801fc81f560ace14ca01f20533289cf532d09cf13000a38d2ebc3d9918368e0a169c8a4f0503814140f5c0756073783d6d203e86c6037c0387c1c4c26b24535219004e9a8a3a03d92a5d915d407a15471a11400b5005f1097a249ec09a0470649ac1f8a0900a3520302a1ab9196e0cdf035c035f80914a8fc18dd0605547304c443574100518be88ff46d5a1b591b5c8d86036201b180d840d9606e701c381c9c0dbb037c0389809a48a6a451f81380137c0c7f459509d35126c844a020a22a5808e2217e4e1a233a179e558e18be8e260394044282d248e1d285c100508e0085b04e30521862fa36ad1b5c906846c301b18194c0e4e355504815495a1b184d64849802ca023fd0dac86d8436201b240e40072643eb0dae039081c9011fea8c418b70b370b49048a444f88af8240aa4690d8c0dae047f21288128c0a6a4b8e05a48240a1be01c4c0a6a425205a48240a444c520a86c606d7088a411fc84a20535237bd0df286c403648385c0e2805960b490c5f437c01ca0e61c12054b18a6960363023fd09309aca146ea3a61c9ca8c81c9f04814723a1c910e4c8d86036301b240d8406d90387038980db008ff447f212604d1256e20b34327a0802885b11cf0605464f2568c35742d3d18be8fff030a014244cb0289945bb016f018f6074a03fe2a30c4e423dfe090288fe46d5a36180db2070403848124515ae059c0afd059c02bf22b6c2d2436180d880711070f15b882320c27944e0a288517e8a565143048145a72a279173e0ba60617818151fd686ae4239032dc11fc8cdf0340036ad1b5c8d86036301b640df00a6a4517028ec1474049147aba124809bc889e20e90a5b144f230bc50a43fae4a1685050f6d0b0f07f5a9ef83db4a02914b60a5f140da893847faa17047f4120518bea883458f02c7c4fa4272107bdaa215185e0fe74239023f94ab015fa4a1685050f69040145a7a3ffc50ec84ae04af81e39200c8e4f539081b100f0086f109fd284b142ca1968195e100647272393d0e50872a46c301b100d8c06c906d581bc41c8c06c506ef01b7011fe88fe53448a1704e42285b46178f7a942604819285a1415411c3ffc4e4207be53c223ffc185e07f44239023f91b568d86037701bc098ec9a2880fc2d39188e2721141ea2e7c185e0605541f22c68161e0fc643a289ab0c73c3ffd3ecc2d391ffe0b675285a353d0d508505065b832e80d5c06b40302a325c186c8aea07b5232bc200c8e4f439421b100d8c06f1072301b141bbc0f5b4200a275c1e569cfd4ba0813142e181052169e8c5f47ff830581ff6a72103e0aa041161e0fee53df0f6f9400230bc1fdc8472047f2561c4ff42d3d18be8fff13efa30580c780e9a07fda9f844ffc250b42828f6f824021205169c8b9f05d3018150d5c8cb7066f81a004e420c2f03e0a3fb908e408fe46d5a36180db206f004ff228b814760a3a0248a3d69092404de4229048a858d09acc7e7c9f3d4fa427d707ff89e15185e07f442c30fdf858d02c3c4d660fc653df07b187ff83fbd161e9f0209028c5f47ff89ef50b1c0b1e07f7a16911c4c86c606d7023f94e420f7b423903f9d0f6885054b9d040145a7a9ea9095c095f13da09c843c0412290a30405e4f58847213d70f17863fa39391b0c871e4b9c85051dfd08fe4ac389ff85a722d3d1ffe2781134789c840f7ca78a047f236ad1b5e8d8606c781b081c5406e513c329e1517360b9f030a82df90c0a8c6e435723579196e0cba06830343813ac9b3a0bf87a621ffe047203fa230bd3c2c9e081ffe250b42828f6a93518b4e85a729c8016ce8d4f435421aa9196e0cba065f01a180d5c06b4034281815192e276e13598942d0a0a1ec618bea74b047f236ad1b5c8d86036301b640ddc06f00387039381cb40e261390830d915d40c6e5285a19000a0a0c7f47ada12054ea4051e0248a2ce933bc120518be891613a689b6c63fc317d18de57224e68a72104eb031b94a168640028289cdc4e7886d946db236180d8c0dc6038b272a8200a12051eb688de023826868362a1b184e243d6e11fe8dab46d7a36181b1e06c2071501b944e4209d605a7a31b94a16a6ce028282df90bca099e42630f5b8503a61f85a722e6c173e0605435723579196e0cba0683034380c309c5212dc105213ac26b34e170c5f46db01be00e5026e018ff0401537d048185a7a30bc0c2a0c6e432009b154db4a702136c08fe8200a12054de026f707bd211c011bc041442100231c22686bba0802a6894238836d9082886c602101aee8240a317d0d8486c546c301b181bdc071106db01ca018fea6e007bd22cdc11be16440b490481446f014780922892f14d5051e263b0b4f447fa36ad1b5e8d8606c781b081c5406e513670b7e859b82a5857fc1005179e099f44cf212c012dc195e020a213147adc100518be8f7647e3211c811fc8dab46c301bc00df807090727031fd166e051e057fa140110bc2a6a0a9c935a18be86f8071301ca014d491140b49040045a722e7c0ba4238e054f210602a8423fd4d1223fa173e05d211c726998200a1205092288e7446381b5143ec10521ffe0e8f123887e485a7a36ad0db08d860364838a80e4c9626169c8cbf51db21980173e580e11bc98d6080284814238a637931a84148200a120518bea66d020a211b808e20491424c024bc0b488a6a4653059e888a85a4862fa2fac192e0ca7086f8c6e836c299850d920bc70393062e8240a317d11fe88fe42328231c092284a204a3029a90b4886490b2d0b4f46d5a1b611b0c06c9071501c9816fc85e60c5d0b4e435c21ae9196e065e035701aa431de1816169e86c24364236180d920e4707170587c31741c904b188bc70c5d0a2f09bd04014240a39390e50872a46c301b180d920dab036281b7011fe88fe420a2237c118e124608028e474392a1c991b0c0d8f036481b081c5406e5036c010514444842011ff16b8132d08da028c16388240a1b642ac443ae089c158a0c30942e4c2e120608ca054204b5823fd108c93180dad06c24362a36180d8c0dab06db023fd11fc8464046f849184c3811c4152c08fe442fa36ad1b0c365a0800843602a821545157e0836115d0400424023ffc116c045c048781d441d8e0765476783b58100c04060483012144a840ebb52f1097850a020b4e52f22942d173e060546afa19780d6c93ee4a1a12a20c5905880ec125cc4803239391b0c0dab12e9223f949f0250b52eb08ba831641860185e0eae42390762874f228384a16a1944b1b0c2f030b246985a7296140c0a86ae46afa1ac5196e065e033001a700d4c0d4f035c0331c19b606b6033482d9d4b60258f423a018b10a0c0a07021d03ab94aba116208e21052169c85d212c7a185418dc8640061783ffc0ec48b360563a113008a00eaa52ce21b181b5c08fe4239018607574120518be8db606df81be01c4c0728063fa28fc166e10c40535267a8248c3a794a8c8756141c8756169e8716039202df90c5c8b8e18b70d861c550b4e52bba2e7c192e0b6746a7a1aa5196e065e035701ae80c0c8c6e42f90ebe92b5818194ae40b4e51cb969285a72190417dc0b6746a7a32dc1ad418a6169c86ae465b8353cb49417e1237c2d3d0dc8071603920952820c00b7e461d862e92a18eae8226011404aac3aaa09f88a4613ed070946c30dab851d02618204a86c606e78376c0df004e14535213450a28101522bf0b4f511124180172e317a0a081d5a22161692148c87560a041d5a169ca5015292a94f449d68e1e0a0a22ea1297a19044a640c6e42fb018151abc8cba06b3060e835c232dc0d5c8b8e169c862945cf817480c2a238e0302a2a790d5c94651abd0b4e45b3a353d0d528cb7032f019900ccc0691034a01ab81ad406ba0302a94380c528c970637217c8089205400457a2afc54f419050de414044a122469431824c991c3a72a40c820c5a46b5a32e81a1c04f00ead0b4e430321ab9196e0d4f127c8b67862d2935d1c3c93bd0a0a1d5a49de246943180932545d40c5a460d87568593864a85a7216a0470ea4dc42f90190418b48d6b435b235b91974065e065f01a481abe06960302a15000ba02a7a0c0c8d5f432f01ad818b48c1a0ead0b4e525a239dc0f9c0656125a893390b50932248d286301264a8f3547062d3a470c2d3a496a121e11c3a92f50c820c5a46b7232f80d2c10bf119622f485a7218191abe865e035b018b10ba410bf2ad705051ebd0400424022d3948f484400220822180e920402032b092490b5024960303235791abe8cba032f01a480d340d2b035b0924c169ca3874316231690c8405d202ae124e924988e1d0c828e0a0a0a39be492015de115f0b4e524502d9d1a9e8cb7033308af85a7217080be005c11175065c80c528c5a4503822bd46c0866642fc01930196e069c158d244e47dd0195845d4247045f701518471c23b6085f85509237246782f90c6e923608ed885fc17e048d285050f61237546fd06ba18dd245b42fc09180169c956b42a828e991b6415144766a36a51ec0281d1bf41001169ca38e11db018150aa28550435722a38196e081a46a7829e85b3c2d3948768bd605eb8301d0d5c8d5f4358a32dc0cbc0660065b034ac0cd210bf02a8a100131ce883608b30b4e519a81958479aa3f9520ea1ae10d748cb7032f01ab80d640d6a03548181548440b6751baa17080be005c10503818a5192e197246c10b4e42d409070173e23530c53241a481f0505090f10bf82002151817dc238e0302a2a790d5c8418065b88d411a5c42f6169ca4030302a1ab91abe8cb7032f0353c0d6c0b6742e08615062d4900047fe18d9217f05f043790b4e45b3a353d196e06b206b523ec85a728e9847b023ea05b3a353d196e0694035701ac81ad405504302a8e810a8a8f42169ca3e211c7018150aa08d5e46afa17491ca42d390ba00b9f02fb0154118dc86964320832f81adc18a60d7086ba465b819780d2806ae035488cbc302c18c035888a0746d523c747670cb6465da32dc0cbc06ae478510bf421b032ed31ce065e0b450606835d03559118c28a832541a511a56a38e465b819781a9e06b806afa231865b28e6c65dc15185b3c1001169c86560303255ad258a86ae465b832d81a9e054605b3a29e8acfc2d390be005c202e08154546b88e3a18dca1bb464b814140c1c18a6196e065e035701ae91c441aa50cbc06ba43790cba032f035980d6c062950cd2353834a234ad196e065e035c0357c2b48181623fc880216cea1bb0da60d4f82e088ba862d412011ffe092b164d0b4e463726b11196e0d4f102902d9d18b4914120b50b4e435c21ae9196e065e0357035a80d5211c70c0d0b6748a2069485a728d8016ce86a84354a32e80cbc06b4035d030d91aa42d390be005c1097a0629834a21a59196e0cbe035c035b818dc8c970c53119c0c5306410c1d0bee02fc23368200218150d5c8cb7065b01a70103484240ac5040145a7a23fd1b5686d646d7236180d8806c60361038a80d940de7037c0105116fc8a6a48ae084691400c6e88a908b880cac231a45070141476fc2d390aa295ef0aa1040042a8a8c95106c15c31a9f0b6742fb0c6e820022d390aa28550481e020d816ce845942e8019a5259c181645e88436118b232dd18941a500d5c1ac4081e220085a72353c460605514695a1a590cbc0cbe06af835b80c0a862c462d2325c173e814a08008b4e4953020d816ce84594667a19a50cbc0660069581ac40aa085d00c0b0cb725430b4e4c770639c18b486064302a19040b8286ee141c0a070ee10d6a435b232dc0cbc0d4f035c0357d11942fb8302c1205169e8c5f42c50893c45628b7b0305030581eb4865611600124544528a3e036303898459605a5512da237811be22b20f83048144a30167011fc8fee46d5a5ccc1b0c17200378027f83e0c10050db28db646c301b181b5606c5047f223fd08ca101f020a21f0508e2225c1fdd2279115721e45115c2d3d18bea2a4512b088a50d8c0ddb07130449144a2169608028481462fa12452ddc06d9436d236d90db88d86036201b180d920dab0388837680e5408fe447fa16990b4a846505938105144e6885b042b88a1418fe8a3f0329196485a7a317d0bdc0bde138d04c013ef0b4e435c21ae9196e065e035701aa4893c120544d60491436ca36180e0456b608028efb032b0407c082887a24238889703d44898844b088a609028b4f45fd02ce8128e1d0102689c64832b0896d11bc08df03c023c5d2e665c8217f408fe4ae30dae836303818ad6c120509481900451f0f578503862c82f702f79110c165008c808ff46d721b181c0c0e260ad685a684e3a13890858229e08028b4f4573215c9172c223c049b220fc543c317d191e184a08c823fe16ce85f60c0b0401436883718205a233a2b48060545a7217e0c67425dc5b3c267912d6085b082921f4224904710b3d04014362836b811fc88ff4237105091030c6e8830099f8240a2cb80b38094707f5a271c0a8a0f574b54a17e808a006a8482a0ac78200a107844b412050dd286ea46c301b100db206d606f7812452e3423fa21a292b72d8705f20c0d06c5037202679133e8987354921bb0c0b0b4e46078182018ae86562545065e19fd04d10376038ece3241b106c3c309c62dc1b180dc85762169c8d6a435b232dc0cbc0d4f06af818190c0a85f12d2505890fc507f242c40fce83ba21620775c13c1106e12d21f5685881f4d21d7169d21d41f8d0c2e02348315908f289db09f5082f09690bbf05dd8b6790890e9e8f4d016203f7412010a54a1cb063721464146e09d6398d0c1a0caf2315909e8275a1b8c5762080092b6447b26cd108c2568a0d88395e0e22169a0c2c0c2e1ef50a2b3aed05f818dd0b4e50d8831b90d7086ba465b819781ad406a90c77862c85a7217d8192e0b6750cc862c834001ae018dc85f9051b09bb825b0b7e86a781ae0f78c1001090088b6022e04f085a7a2fe816fc85e947152361838d41414316444dc6a7c12011436275a183413ca241e1202169c8cde48d4a1980173e0d6f0c590b4e43362336d19bc8cb7032f019801a9e0d5f06b787bb831641001169c9fa4509e239ec1d6c0fb7040782d5816b62177050787b990a3885a018b48d6a435b232dc0cbc0679068f8132809808a2f07afa14a90a225bfa09940f5f460d08535145e21540316235a91ad686b6465b832e80cbc06b806ad8357c18dc85f9082c25594603430b813de0c6e435c232dc0cd8068e3fad04c04fea019e90c588cba061711b882730273809809fd4033d231690c588cba07afa30b80d7249ae169ca0cc062d235a91ad686b646b7a32dc1974065e0330032d819be0679067d834181a9e06b806bf0355c1ab60d1f06af83378424285ac1078957c90870844813ac211c0f79211a827302738fd74100141601fc14fd7265a108c215214213081a820021201116c08b708f30b4e5068083d10b5005d1025f0273c180c86054200283f01034a0f84417011e513d6052a432215658737a5595202e89e632eb0480495b223d9117e4942169c8b675077a1398139c7f52080084ca106d87f5112f413cf4517854850830082e02e2a11e50be004d004f7831b923ae85f9082c2157864f41001090084410221010141cde84c048eb828bc202e31ba09d413ea08008480445b01170fc841001090089cf1022282e9116c08b7076701d5918340479433623379196e066006a781ae01ade7bc60800a08f1059255f1409e8d5f42131575833e09979049039bc41360400505521098085415f4132f04005050a32dc19ee1019443705b2c1034967d09850400465b019e4103484c244371552820022d39174c121e025e018b110348d6e4437164f860d07e600870406612ec097710278822118340c1b3fed059c2c6b0400424022d3940d284020483881d40c5889ef0617013d840a48cb7033601a3808f2852a496083218c6ec35a91ad686b6465b832e80cbc205243460347c0c6005190513852a8200281800c588d6a46b7232dc197c0cb6067d20468200227bc185c04f61029232dc0cd8068e047b214a910dc0c86040d2571063742d391a9e06b83cc7040043a4855f10d5c8d5f465b81978196c067c040d221b880cc80401cde1fc143ab03dac08008b4e501422e9813de0c2e1019a46b012f4155249e7a20b823cc1001169c9fcc43060170418dc91e8435ca10981974067a09810b4e4316235a91ad686b6465b832e80cbc06b806b30347c1abe2015428c828bc18dc9fd4432081744603414a9190c0c6e4fdf2474c30742d3918340c1b0ff187fd8400285d105d3047f8240e86054316235ad19740d5b3ab7040045a722d9d0d508cba033d025fd09828426295104004ff2848085a727bec18dc8c2e0316235a91ad686b6465b832e80cbc0d4f06ad8357c16ce85d10ec71207845b011704ef455f1141e0d5f435823df90cbc0cbe066d81ad80d20062c427b027bc0a5484ee08f3040046b5235bd196e0660033c833783f4c130208008b4e45d3027bc16ce8d4f4354232dc1974066c033d1fc085078f5b82602109847b42d39185c062c46b5235ad196e0cba033c834180d100d660275013e911ac04c042d4060e8200235a91ade8cb70330019e419bc097e4213010a847b4100109009f8e440b811701d9c1f9103ab2283c1d5c9e150f7d905c867ba33e9196e0cbe06a781ae01adc7bc632ea1d5a32d01d5a183665a2080084804f73a102808800441044301d24080404050483812183de48e6f45a723ffc3df61f394318030680a240c5a46b5235ad0d6c8d6e465b832e80cbc0cbe0344034980d3806a606a7833581a1c0692034d01a941af40ccf06af81a5809e49f3f452387d690c320618059b07d205b3c2d391ffe09f74236023a8166c1f4805b3a7d3d17fc0600158d12be42b282d390c048ab742e80154053fc2d390b5005f009692513d257c8a7702ac815242b0c7cf00c0c8568257d1f3a42ff08af856706058637230b83c2a85190316235a91ad686b646b7232dc1974065e065f01a201a4c069c06a7835f81a1c0692034d01a941ab60ccf068f8357c0d2c09f7423602d393df81f0842d407c58159c22be0a4c04f24475017e03e1a06024969215980aca29fa169c860002e1015890aa21526169c8fff05b3a17d8251c8c9e42a302aec0c048be64593029fc55b42768f37c2d390d7086ba465b819781ad406a9062d276a83164283c39cc78886374439836cc79982004325c0c2a11c6180d0b4e43208183031de301a169c8a0f0f33a7a083da40f5b47af813a91a0c86844342a32dc0cbc0cbe06b501ae80d540c5a431621860185c798e09009e8f0f612276809d80511062d212291ad48d6f465b819801a0c0cde04eb211a423cc7ad53d7a8c2e028c879d031641ee413ac8d064342a32dc197c0d6a03551e228f56027591a0c8684465b819781ad406ba09358c5a824027a55196e06b806372306818b48d6b435b232e80cbc0d0e068f813c908c0048a428c0273c80bc1610161c1f8a18be8e4e072d1ae58336035a818b4862c44ed827a823cc337d0ce28ce6465b819780cc00d6a0342035dc18b4862c44eb23068cf5c2d3917ac0bd707bf23dad3cf21e6c427a027a8f3bc149813b4494a3ce689db062d279c435b411e519b6865e068f8273c29545b550b384c5e0c5886b6432f0357c139e55f2139e798a117e0496420b08f788b40b678240278483c0e86300f0a81ee41eb69e1d465b832d819be0cea06a7835f83c448d6b435b235bd1974065e0330034381a3e0cde0f198791013bc852a4230028dc24541201169c85220288812293c701968423ca306c12760b6742fb0c9e8200211841034846808b208f6820021201169c8c9a0326018540a548b6742888306c0914996842308206908d008f6421204a085a7231690c588c1b030a8b6786ad01ab81ad40c5a43162306c192e1d8e180d05190617040d0cf7455f11efc8f6b435723579196e0cba0e83234380a22046013bd040045a72774d196e0cb603440353c0d700c6e4cba83d6d1ebe1d0645130778c16ce86180316227d91ad686b646b7a23581974065e0330020690ce80d5f066f022fc11ee8416024b2321c17dc301a080084804306017c018b492d24a27a35ad254c8559024a032e8256c869208c58106053f419b00d0c068e06ad01ab81ad40c5a43162771d32ea1ac442b287b28240231b90d7286ba46bb235dd1974065e065f019800d020689065d81a100d520cff06730765809149dae07ada76610a2204600804852a8ed581340258476a2145e76a21836061816cf04804ecb012293b309d9d0295227b808f288f6423003d7c8b24120139ca092707af8459047bc6cbd0a223d6e169c969503dc83d6d18360b67490622e7c2aca18160800848045a7212a812ae04ac04ad01cc80ea00784078f0201c16ae05ae0e81212483aee8a0f077fa1df93a0c99753a471bb63aeb0b2a0c95077e43c4a1650139e1d6f4d261d5a824023be932b41b4e49fc21229196e1ce50336035680d5c0d6a062d218b109dc0479423504bd120b0926342b40be685a7a317d3a4e0a6a46f7237bd0df08d86036201b180ddc06f00715039381cae06e404eb874d018dc8c96063fa743d196e1d06077fa261839fa89fb430a0233c0c588d6f43300337811ec843004cd26d2c4cf412010d7086b946bba32dc1974066006b501a2419cc062c424521850e23c120114741d180e8f8eff865b835a80c588c2e063721ae51aee8cba033001a2419cc740e3a228a3a065b83bfd1ad40c2e0c590dc613351b950da70efa8357035a818b4862c460b8325c0c948bdf180d0bf609c50480466f81a202d2a122a139e73ee18be86f8039406b50535437780de470e639889bb60e75a148839da8cb70e6c031b91aee8a0f033003bfd0efc8ce639cb06b80e6d8c6e8e6a031b939b08cb70e6ca1464e6ac12010a4405110cf721229196e04690336035a829fa11e639b08cb70cf71cd586b5018b1185c0a0f1dff0480435c21ae51aee8cb7065d019800d0c068906730283c1dfe877e4b4a8277908c0122a3980730618fe852014d5195336a71b4f39550c6e435c21ae51aee8cb7065d019800cd80d6a03448339818b49c810c590cdf4673232dc0cc006ae06b5035dc23d41816376c729e0c880c86254704804240a71c50a201c7c42b207275196e0cdf0dca9c8d8240212050d5c0d6a0302a18b1192e0c6e435ca35dd19740660034481ad019cc1c870535237b91b0c06d90248a24dce41c120133480c364b4a812290a221dfa09009373047b212292d2a4e561e1e9c70465b8345c1ad40c5a42b406f6908601ba109b98a278e379c038dcd0789852b070e0224886c606ef01bc8388a1c58465b81ae038c21dfa138e84e142ec8bf7824021205382e87894593816990e228d86036c9c0c824021a180d1c0d6a0295218b119340614063721ae51974068903bf2275c13bc8460024525a5436a83bfe19be8ce6465b819801ad40d770316231b90c280c2e077fa261813ae13fa0ac8077e4240212051dee8a2a0e0ba32dc0cd80686034701ab813bc852a4302a118019360c6e435ca35dd19740660034483398091489370b4a824e809228eff447b2261808606c9e09008481462fa337c0d700c6e464b031fd0e5486c9036e01245126e048a4230027791a1c8cba068f035acc8741df90f129bff465b9bdc866f81ae018dc8c960dcb2100509008481462fa37b91bde86f946c301b100d9206d90382039380da40e0f038a0124518fe89370593812290b48846002ce065a10ad80c170573215c50842119a09009bca090304804240a44910d8c06c50372037781bfe07160dc486edc0efc997503c4a6e69196e06860347035a813bc852a431621180145c0c9a0535231b91bdc8d7746c3019800db20ce60248a24dc24546ed532ea1dfa0900877e428881e2537348cb70357035a80c0a8c5a4316213b8192e0c6e435ca35dd19740660093503398245465d40f129b9a465b819b01ad414fd11ef06b806372325837240a6a4517028e833dc3bfe18be8dee437ca36180d920e4e038a031fd164e169a0a200a560daf81df913ae19750240a317d1dee8a2a0db5232dc0d700c6e464b031fd1c9c8e4f4395236180d8806c9038881b700b4a849142ce025181e2c95900cdb8eff8240219980d1c06ae022c211650a548605430321278193643de08028b4f477ba10e40f0c9aee4b8c012d808288b7e44c3902c84c304fe877d21df932ea192f369d1aea36930680035c1954895b860585c782eac5bf46bac0f0c84390d8a06d0c2ab23bea09b4077e43c4a65d40b080f164b5e06cd018b4862c430b031b9365e86b84277156a8240235a9256c8cb702301645863721ae10d728cb7065d01a381a36051c0a550b4f436ca1b691b6c8d86036201b181b8c0dda0378837780e2c099a44eb812d8134c04fe45bf22ebc2714120109028c5f449b8120809229aaf036ca1b711df48d860364837b80e541af7053523bdd1454077e463fa65d4192c07894637216100d708f16465b811a88edc317d147e0a3a063fa3bfd0c80046934510cb70333045885a7a1b900e2c55a20b101e260f12858832b7052a43162326828e4329c63fc6b0035a2198e04e782b38d69c317d1b568dae46c301b180dbc0e4e037c0129514d48b3a05150c7f8cb0a65d8cf2c21f8356a86c24362a36180d8c070203940401832ec0bfa0afa815a889241ab81ad4060643208c5a8240a245835629006472721ca11b0c06c606d581b1435648401443d021d820a465d8cd0c57d4d5741ab830341468c9f46aa41df484e632c307280ac591098d4206a8c32ec195304e79a1b84b5841484e7865d808029a8e043d021d8082886c246c3a1b151b1c8d86036201b181b1e0dee0388839580de2072806ef9a0e8200a159034e21a86020a25b54350a99a41e2d087734e11a78090304014240a233c33381a4d423e0273c34d485640d37869c4082886c24362a36180d8c0dee0884a1268535421ec0ad21e1a080299a4078b25b5410f4105208028c5f443d010510d848d874362a36180d8806c606f701c440da80dda06e781ca034ae8a3f086f9a288240a317d14d4849a051581450d1a4181918b4862c464b919c8cbb1a4b828a0ef78d170654c139e0481462fa1df932ea1a280535224bc09340a2b028a023fd1b568dae46c301b181b4e0dce0376039381c4c04d1063fa67a80b4886520bb888e786f721be11b0c06c60361036b8cd0c28b814740eff4cf7213e1196e06894357035a819740605431621ae48f4c23f91b5686d646d7236180d8806c6037701bc01c9c0e57037c0389809028c5f43bf2275c32ea19fe452b01268145619ea02d2231fd1e2c86500cdb827f877fc317d14d48a2e051f828e818fe8eff4595067b9196e06ae06b50181918b48bdf060b864a834401ae009f28c2e18dd0481462fa1268145615960b490481462fa65000efc99750cd8023f91b568dae46c301b180db206de037701bc00e440e4e07130124513ae0937051f01e25337c0f1642ce01691094a8b270226031fd192c0c6e435c232dc0ccc06ae0303243dc457c2ba8336e0eff44ff25d050c280c96240506190b90235a9196e0688035c05a8027cc1005090288cf0cce0641c092286d946db236180d8c0dab036299788517028e831e63bfe080288fe447fa6670118e105208e065fa08028c5f458785b54082888c7047fa5b851b569068459503618166e569e080284814803239390e50872a46c301b180d920dab036281b70092289370c92a1600c8e43bfd08e20a07078b2233c08e064120828992811ff058a0f130c1a0caf2659862d41514153c86944695a32dc0cbc06b806af831b90bf0181618b484f146b5a32e86874100510b6085709c90efa4567195283bf214141834051213bf05660f0d06704673232e80cc0068106bb864fc637415a0787c1201325a1069435723579196e0cba066f81a000d700d0e0245264fc18dc8a260ca001df91834277e0a0a1dfa0bf2434a113c09b7434021a05196e0cba0332019980d5c06b90457a181920b00c6e42f90449865b81ab8834c146808a405fa04dba46f4302c11943c4c14a92d82137208029006472721ca11b0c06c606d581b14323208fe447fa11b8c8842c3c1634058a319910694357232dc0d0005fa022809ba882807898252190082828144418b4862c429523068193431ba11be08de078b23bfd2e408619089b09f68240a317d09440520047f236ad1b5c8d860363039381c4c0c7f459385a48b90218642c8635aa1a561546173e2d9e08008d6a435b235b9196e065e065f1727820021ab91abe86b1465b819780cc00cb60695819a4b92431b921da2d9e08501162096813ca169c8cb6465fa32dc0cc00694035703558153c860642e10b67863724168b494100518be8654032c8296c14be05320533832bc167e177504e7862580fcc0fa707e701d001d7607c503c303f3c1f4c0f0e063fa39391c9e872846c301b100d8c0dc606df01b1408288847023701295089808a6021601e99159c05fa0c4fa2ee84cf4120126be90db0302a12290d62888e0330019a4457c100108028b4e462fa159831048a6b029b029b80f0a07dc07df031fd0bc40e4f439425c4c0d8806c60bbd07a482f10100108028b4e462fa619509540957025601e101e3e0f26063fa393d0e5086c40363036f80d8a0414423701295089808a6077d246e50bf406ae48de09ba82002317d307a840204030613030b48f2707df83ff8308e31fe30a6985643c803ee8c23c5e212f4085051ecd0c5f463fa17a81fd697f64bd02281cbf4c30380ffc0fee4bd02281cbe8c10051c9c872846c301b180da20dab03628105108dc5c7a0800840142402317d0ad218214220822181ccc073e03a503a680e8a8c7f4727a1ca10d8806c606df01b140828846e0252a22980e6c854508dca17e89ab4100108028b4e462fa1d8030248c0e0607818201e4e0fbf07ff018a518fe98071ad504004200a317d300085ea03c803ee80ffc157c463fa1ab90e508cb70363032d80d8a081a442384148bc425e81140e17d10bf805fc82fec17f4478305b1077dc3e6c2d883d5e18be97c218ff0f860b6207a5862fa5fa418fe8e4e46c3037182bb05f7a169e8c5f45fd017b817bc0b6a05b783dfd130c04e24be186ec85a7a317d17f40c7f472725f091b0c05b602dc81ee91b8c071a04c3159b85a7a317d17f4060a060b02dac0b7007c14854023781eb489fe44c301bc11b0c56760800840147272393d0e50872946c301b100d8c0d8f0374836f80d8a06e8020a2211c08dc081a4252a32d9089808a6065b813480ccc06ae0457a18150c0c84460aef82f7c09b016c41e550401462fa3f980fac07f103c501f2018fe97330727a1ca12e40062c436201b180f78861406df01bc40d8a08de0280210510858129608028c5f47f703fac1f5e07ca078b831fd2d880e4f439421ea10d8806c606df01b140828846e045304a58200a1038082a07f12ee1098609c517210b8681e24139e040045a725d61181e060803a601da81f9c87f64314a15a41ad48d6e465b832f8196c0696040d242fc0a90154218be8fe6063fa393d0e5086c4036301bc41c8c0dde04eb85d042e8c957c47f523df91abe91532e410760074381f890ad2173c1ecd0b4f446f027f913f68bb60c41050503e401fb92e661720031621ef10c2808de13fd0d6a435b235b9196e065e065f032d81a9e06b806af81a58217e57fa196c0ccf034b02069217e10fe0aa105e20fc50a07030c862c846708fa86139106838a21b2437cc12885354186457741005169e896f021105c445bf42a79237634ae169e855442eb05568b6b840182c50fab8803212051c9c872a46c301b241b560dba036e01245089408c7049b2168447fc12011ad486b6465b8197819be0cfb034001ae01a3e048a42680405c113c0c6e42fc89bb8240a1b090d8a8d860363036ac0e220db6047fa59102d34135909b085ca0be908ff489911098200a2c6811fe88fe42d2a108411ce8af60aa9041e021004d68240a317d0d8a9317436302cdc1b6c07280884a562c248c5668200418b11ad48cb7068301a2009d413e60bc4453e19f60680217705f905130c6e8240214300cac14aa08d80619047b255b8316410010864086b103516022c1b0dab46d721b611b0c06c60364838a81c9c0e26039316248af1881a8af3114f85a725834132e95de4302a2659170c05d116cf051918dd06fe46ffa1c011b0c06c606c7838a81c9c0e260392962482348146027c415a47d342fb85b3c1064477c10010900906a04930206911ac23be0d745692169c8b9e098106664334232dc197c06b803480569029541001103484c0432e232e833d424a829541248248c2d39196c8cbb465fa32dc0cbc0660067b81ab80d740d5604cba569016ce8b860c0d040046a7a3559196e06600333032fc08b2888f10350cb6465da32fd196e065e033001ab80d740d560ad2112785a7219992bbc8cb702f89151840d2265d083411662274265e169e86c84b2121b240bcc0bc707170b7e865b232dc3314337c24541260248c44d427cc1b090d8a931746c301b181c8e07280aca9109865b232dc8edc34180d1004ea09f10491459b958b847584fa820021aa10d548d56465d032f80cc006890342832fcb13c58702004206909d408d609f10b4f42c6016990b4a959545e3817985bf456ac250432d82b08206a19be8671465b8197819ee0cbb04cb21001169c84ba085b82d9d2af2206a169c8bbe2b59048046a7a1aa5196e065e0336019c4afbc19801aac2d9e0cc0355a169c8bd605eb860485a7257982b48055142a8218190b84579e0914846a11ed04e91def0cfa4ad088f6827407a68274879a8227081a82e1017405b3c436c21bc0c074964109788a7a5744af342a3c5b3c2d390bc005de16cf089a0915076007438453c7a7c17e87a3419990cd28cb7033001ae00d6256a608028b4f44ad812b84cd41a51196e337e113e11621a9e86a946ab232dc0cbc06600333019c4197e425e165456e209d21e660ad486c61c0d10c00d750cb703330459865b866685a7a317d0c380c3b063fa2df90e5086c60e2d059e0b490c5f436121b151b0c06c6072b01ca09fcc1650167c0ad715f50bfa0ad505e116cf0cba19d7089f091515a40c0d06c60e510e4e18ff0b1b02c60774865510ab865b8d7e8234081a865f066e84c304e18547081a8329059e86e301c680bd2267a10dc086709e7a487840d42cdc63fc317d18bc862e46470194063fc1bc41c8c09fb44ff2131831042ca863fc4adc30342c680b141f8a1b568d860de1157d0801040045a721a001a9e0b67485502f68250626ee169c8bd605eb8c0684b30997834d01a94164c2aea132e865e0cf9115a16fd0400447b223dd251455921ade866019bd05940923112e0c0d0cb7033608f784cfa4568179e2dfa0aca2f9a250a206a0bca2dfa0b38124609028c5f451d8147809228c7f436e21b2439541001169c955244038203816ae05ae290b0b4e4a94054d02a7e152145eb82f680b5205ac0603253910d5c8d5f465b8197819b608f6447ba22fca5d4100109008441022101d240804040509aa8521517de114224830400424022d3917ac15214220811080804040509aa8521517de491e08008b4e429b01010101e0b5605ad93e78200246b011ec88f74a85a22fc26aa14e445f7848781034842a04278543d2a1c0d6a062d219049b9c4831196e0680093609ba8a7d254142a0e14bd24d91275093d84d08a7e2191009a08cfb465b8345c1ad40a2742770c5a89f8849b4a79c536929dc13f10a79a32dc297485f029c7068e06b5014a918b48a3623390b4e43220538d196e06b206b50316909dc05c10c1d084f103514a8279f048045a72337c0d7014ba4245231b90b50049c23af0400424022d392986925d0245211a00938046902350470429908cb7065b052e9103485a8020e131086b5048300c588c5a464312f489f884a0418dc94b34306052e9196e068e090612df82402337c0d000d4f0245242a80a3447da18b48d6a46b5a1ad9196e0cba032f0337c1af40d1f0926052a820022d39101c080f0a4b22f5817ae0634060321ab91abe8cb7032f0359c19b606b6047b24a2831641001169c8b6748d60353d0d5088f6465b832e8085408d7046b0213c1ad40681035a0402c944c1001169c9447429b051e8279e8957025603c782840942628ed0400424022d3908124f8a08008b4e49e7a255c09580f1e0a10250a9146c145f4a33831690c820c6e48ff937386b5235ad196e0cba035c01a4818dc85f20a811455030321ab91abe8cb7032f01ae00d6c0c6e4a158c5a8a1c023dd19b48cba0349015a453fc31691ad48d6b465b832e80d700d7a03230c6e820022d3927ce8957025601cc81e3c14204a13050a9146c1437465b819b011ee84600efd0480435c031b928560c5a46b5a4ad91974049406bd019190be43c3e18341dfa0a54868e465b81a00961412010a4409270513023dd27fc19b209009412062d235a91ade8cb703300337c0d000cde0245223d90a34049c136f04804a01823dd0cd88cdb465b8197819be0680035c0347c0914851a026e2495029544fa827f08522027704fe9196e0680035c045e026e4345c513c192863fc4fc418dc8a3602fc814a909b891bc0d1d0480435c235dd196e06600347033989dcc3218183413c0118d0400424022d3927a0840a0220811080e92090705b3a46b023ae0d4f4354a23dd196e065e0335035a80d740c5a46372306846344f1808008b4e440d232d923108cb705eb02f5c0d5c301a08008b4e453783edc276e85650fa90480433523359196e0cba066f834780914851a0a5513a6062d235a90d6c8cb7032f01ae0199e0d1f06af818190c0a90580637219100a5489b608b1048049b784e0827288cb7033601ab81ad408f6482c018b118dc8d7743300339809148469023512f482402337c0d70048a46372146820b08d5e46afa1ac11974065e065f01a3019b60690047ba49342954120126e68cb7035c031b9146c105846afa1ac10cbc0cbe066d81a4011ee89270a55066c0359023dd08c0183a0c8406410303235791974069a02ad07d482402357d0d62865e03300336c0cd208f74493045982002437840d41001169c8a6e0537817e808a006054825856285a7216a00b5205aa05ab02d5c2566119b08c4023d911ee933342402235c11ac131b449384ce418b48d6a46b5a1ad9196e0cba032f01ae01af40d1f23250b4e43060170425b01281097a062c8200212011034844102210241c23ae1326460d84715118c86b8465b866a862d235a90d6c8cb7032f01ae01abe0c6e42f8131c84eb89fe82fd0c0682002101408d04b1e0d881b2a0d8486c546c301b180e22072820c511ff18dd048045a724bc025ba860c02e20466c23d092d8047ba18b1117e12c7428d0127008d2046a097a217e4180c86ae46afa32dc0cbc06790340019f0132e475618dc8c36435ca32e835a42d390b8205f0062d235ad0d6c8d6f465d019780cc0068c068f8337811ee88bf02308289c0a54851a258f0400462d24b491ade8837256b0d6a435b232dc0cbc06b806af91d3862d217151ad68cba1aaf06600d63048044870146808a411d518dd115b0d63048048db848a82a8a44b4303432e834d417e826e419a81ad411d218b50fff0463216480a24191a0bf210aa48768c6e865b86ae86b7a198019bc23de08008480440b022d8116e0488076701da89084100108380836047ba44ec22cc2d39170e05c2062d2450430341a442a0410010900915742a8a11041a548d2b434b232e80cbc0cbe03328333c0cdc0459447ba2498083211260c5885d446b5232dc35642358944430d83164235c61b4353d196e19b208c2183a13bc183a085013720924122a146c05f9060321ac1197c06900a550cfb467fa32dc197c06ae06bb117986430316909a08d6a465b8cfb8248a29a922181b66196e0cfb09a10c1a18dd0cda035a035ac08f2862c4234811a861b412010bf211c14603212702280357e19be8ce6465b819800d5c0d6a06bb8301918b485f906430c6e86032450462d411a424541b18362c150054f413b8513c12010a340522024521250323449051ad48cb70340026e9097448d6169c862c462d22e980c2a09ba434021a05196e0cba090621ae48ce435a91ad686b6465b832e80cbc0680068301ae019de0d0e06af826ed180c8a360291028bc18dc89d60320812d013be39be193c31ba196c8cbb465b819781ad4120c435d119f85a72303c0ed40c5a48c5a35a9196e32da235811ea127414aa1034846809150b4e4357035a8180c8b9f0c590b4e48ff03019173e05f60316231b91ad48cb70d7106ae46afa32dc0cbc06b8035b031b90c2a18b2093826ee1034846a045f848a865b232ed196e065e0357035a80d740c0643162325c6374476d196e06b80637223d919b68cde432f019801abe0d6f06032325c316419b047b4339918dc86601aef0a3602fc91d18805230b8260c45ec5a74306c46342d39137686804340a32dc197406ae06b501aa0180c8c5a42e08b6785a7217040c180c6e451b017e4180c89bb4357232dc340419781abe05fa235506b918dd0b4e466fa19c519cc8cb7032f019800d5c0d6a0354835dc8bec466d17de46a60acc18160cd88cdb466f232dc0cbc0660035c0357c1ade0c064316231690c2a064118dd0b4e433624515169c8cde48bba19800b820d6f18b504804493812500a548a3606372183088bc10010868086f10350b4e465b232ed197e8cb7032f019800d5c0d6a035d0355818b48b6742e081830180c85f918dd0b4e43362336d19bc8cb7032f019801a9e06b806af835bc16ce8c06462d217e40c1831ba0cbc1aa6169e85c922c104004218821a840d444fc6afc2e583254266909c289a609a3096f0a2d06600cd30b4f44cfa2eb84cd415a40872113e489c8551832f06b682b4914f86a78b67826884e2884204248212e86664334a32dc0cc00d4f035c01ac4863c2d9d196e353e146c31ba180c91250d6d0479432f0cdb821c815a422c432e868f444e066dc32f867d434ad0cbc333e196e35aa1ad48cb70d1106c606db049183630dae85a7a2eac1754329e0aa08d5f432f0d2b865b819781a9e0d5f05b3a17c4303419786afc120518be8db6037c038980e5011094248a169509480b3a05352192463fc17c0323428fc63fc32985354329863fc120518be8b3a0252031fd14d48e4e46c30dee83630e26859d0c7f871301ca0200c169a169e8716039202df918b68bab18bd0400440d210a422c428bc140c13ea080084804220011044574120118dc86b846bba32dc0cc00d5a067302f990890122a0d52865e0d750481462fa1b640dbc0e4e218d0d860e2304014388a41251b0c0876043d10b583200c7f85a7232d921b0424a169c8cdf4842232dc17ac0bd720350b4f42e30172062f428d826e441600c0a90af429201ae51aec8cba065f01a0419fe40e620b042d209228c7f446f81480252c1001200a12020cbc32ee0800886620750aaf155d0be60c0d04d020190a2f050384f8826809bb825c899686c301b0820a42d39215e8bd708552416863742d39180e860545eb032ac63742d3917ae41d6169c8c0e074d03b581e4c07d003ff04210212410974333219a5196e066006a781ae00d6241ea08009088040d2226c10cc1162169c8cb6465da32fd196e065e033001ab80d740d5620f50480421b041a820d6122a169c8cdf4338a3399196e065e033001ab80d520d77082c031b91956105a0302a2fbc5b3c12011f36122a09008fff07cb848a8240a25380950124620ba1202113c1162111c11660bf418161b568dae46c301b181c9c0e26080305a583080b7e85a7a2f380bc82dfa18d6122a0900848818dd0cab02f806068655017e4302c17e808a02b1a197434ea11fc88ff42388119420a417e808a00c07456321ab9196e1a72169e87114713236180d8c06c20715036b80dc80b7e447fa17902064267a086c0a7a0aa30436103504d009b90b67440d235590cc032fe196e0d6a0c59040145a7a2638175c04144210099f82f2899e86c301b180d840dae020a211c447f410051b5c06e4080fa23fd0840266a080286c506d70105108e023fa0d5c301e0a0c0bc6132f05120281052a8240a37190dca8d8606c781b641b5e0491446f08fe827309b7851b017e426f428bc148c09d613bd100418bf100210350caf032c8c7f865da19780ce2122a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20660 24755 == neg 8 ||| pos 16 ||| pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 102 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 16 ||| pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 102 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20660 24755 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 4 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 3 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 16 ||| pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 102 ||| pos 103)) (b8 : f 8 = true) (b16 : f 16 = false) (b22 : f 22 = false) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b61 : f 61 = true) (b72 : f 72 = false) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b102 : f 102 = false) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 32, 44, 65, 79, 84, 90, 113, 121, 123, 144, 169, 180, 193, 204, 206] := by
    by_contra hno
    have : (neg 8 ||| pos 16 ||| pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 102 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 204/2=102 by decide, show 204%2=0 by decide] at ek; simp [b102] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, false, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b16 b22 b32 b39 b42 b45 b56 b60 b61 b72 b84 b90 b96 b102 b103

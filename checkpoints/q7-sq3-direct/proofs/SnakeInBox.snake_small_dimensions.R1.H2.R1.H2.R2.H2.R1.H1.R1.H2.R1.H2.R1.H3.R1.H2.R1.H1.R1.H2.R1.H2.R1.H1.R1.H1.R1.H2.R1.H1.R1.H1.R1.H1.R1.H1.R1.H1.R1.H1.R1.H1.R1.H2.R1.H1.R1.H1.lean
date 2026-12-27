import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 469803011)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 1089541) (leaf 11545476112387)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 90719172731011) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))) (.fork (.fork (.fork (leaf 12644987756547) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 91818415939715)))))) (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109412615250051)))) (.fork (.fork (leaf 1122313) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 40134926082057) (.fork (leaf 92918464454791) (leaf 110510650499207)))) (.fork (.fork (leaf 110512261111943) (.fork (leaf 92918464454789) (leaf 110510650499205))) (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 118482109776551452418818180)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 1155085) (leaf 24740957888517))))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 81000833945388945089052676)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 112711552966797)))))) (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 25840603750407)) (.fork (leaf 43432789794823) (.fork (leaf 81605370651179753903570950) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))))) (.fork (.fork (.fork (leaf 79724190736521) (leaf 88520417992845)) (.fork (leaf 88520417992841) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 46731190542357) (leaf 46730922074117)))) (.fork (.fork (leaf 46731190509573) (leaf 83418980840616371454885892)) (.fork (leaf 99516339626117) (.fork (leaf 117110136348821) (leaf 117110136283269))))) (.fork (.fork (.fork (leaf 122109329903209914249134212) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 84023517546408279781031942) (leaf 118209782145159)))))) (.fork (.fork (.fork (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486)) (.fork (leaf 13745439023113) (.fork (leaf 31337759285257) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 26) (leaf 154))))) (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219)))) (.fork (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 6107127827))) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10537361555)) (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))))) (.fork (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 88521223397525) (leaf 121506840682651)) (.fork (leaf 86322065875085) (.fork (leaf 121506572230805) (leaf 121506572230797)))))) (.fork (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))))) (.fork (.fork (.fork (leaf 88521357615255) (leaf 105014032031895)) (.fork (leaf 105014032031887) (.fork (leaf 53330676293663) (leaf 53330676293661)))) (.fork (.fork (leaf 53330676293657) (leaf 106113677910161)) (.fork (leaf 106113677893777) (.fork (leaf 1335331) (leaf 54428308889603))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229502117)))))) (.fork (.fork (.fork (.fork (leaf 126945623549545180858433668) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 88859811120682653817520134))))) (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 127548389367904913555996806) (.fork (leaf 127550160255335989672951942) (leaf 127550160291368085226799238))) (.fork (leaf 1384489) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177)))) (.fork (.fork (leaf 128104447402149) (leaf 128104447402121)) (.fork (leaf 128105521160357) (.fork (leaf 128104447385737) (leaf 128104984289417))))) (.fork (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341)))))) (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 1433647) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105904783) (leaf 131403384971407))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 1450033) (leaf 35737416622125))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737416622121) (leaf 35737416605737)) (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 131177380490088539141456018))))) (.fork (.fork (.fork (leaf 134702859460787) (leaf 134702322573477)) (.fork (leaf 134702859460773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307581975)))))) (.fork (.fork (.fork (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 135802505322675)))) (.fork (.fork (leaf 135801968418983) (leaf 105015642742935)) (.fork (leaf 135802505322663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558569)))) (.fork (.fork (leaf 35737953558553) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184567) (leaf 106115288703145)) (.fork (leaf 136902151184565) (.fork (leaf 136902151184553) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))))) (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))))) (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592305) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969))))) (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575585) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))))) (.fork (.fork (.fork (.fork (leaf 17248559289) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125908377215173)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 136617030286623793684693124)))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))))) (.fork (.fork (.fork (leaf 56629748359175) (leaf 98531217821735768159698950)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 127007486173319)))))) (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 44535120453701)) (.fork (leaf 44535120453641) (.fork (leaf 44535120437257) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))) (.fork (.fork (.fork (leaf 128106595147913) (leaf 128106595131529)) (.fork (leaf 128107668906121) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 99740291233316286277107722) (.fork (leaf 129206509478091) (leaf 1679437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 130306960629963) (.fork (leaf 130305886822541) (leaf 139035177109791426989342916)))) (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 1695823))))) (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 131405532717255) (.fork (leaf 131406606491851) (leaf 122609439694991)))) (.fork (.fork (leaf 131405532717199) (leaf 122609439662223)) (.fork (leaf 131406606491791) (.fork (leaf 139639713815582235803861190) (leaf 1712209)))))) (.fork (.fork (.fork (.fork (leaf 53331750412361) (leaf 53331750395977)) (.fork (leaf 114912858317001) (.fork (leaf 132505178595533) (leaf 114912858316945)))) (.fork (.fork (leaf 114912858284177) (leaf 132505178595473)) (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 132505178579089))))) (.fork (.fork (.fork (leaf 132505178546321) (leaf 102158438020455122562727954)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 1744981)))) (.fork (.fork (leaf 64327672045637) (.fork (leaf 51132995510293) (leaf 64327672045589))) (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 134704470204565) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 1761367) (leaf 52232641470535))))) (.fork (.fork (.fork (leaf 52232641470487) (leaf 65427317907527)) (.fork (leaf 52232641372183) (.fork (leaf 65427317907479) (leaf 65426780905495)))) (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))))) (.fork (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602720521998090390) (leaf 1777753)))) (.fork (.fork (leaf 53332287348761) (leaf 53332287332425)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526963769417))))) (.fork (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 136903762043081)))) (.fork (.fork (leaf 136903762026697) (leaf 142661511833270045606740120)) (.fork (leaf 142662397308512430458568856) (.fork (leaf 142662397308512430324252824) (leaf 1794139))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837))))) (.fork (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 105181121517887267174711324) (leaf 139103053717709)))) (.fork (.fork (leaf 121510330736797) (leaf 139103053652125)) (.fork (leaf 143871470702081848601378972) (.fork (leaf 1826911) (leaf 53332690001999)))))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855)))) (.fork (.fork (leaf 105785658223678075989245982) (leaf 140202699579599)) (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 1843297))))) (.fork (.fork (.fork (leaf 53332690051153) (leaf 70925010329693)) (.fork (leaf 70925010280529) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)))) (.fork (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98))) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (leaf 7718396003)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))))) (.fork (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))) (.fork (.fork (leaf 16309330147) (leaf 15369789635)) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531)))))) (.fork (.fork (.fork (.fork (leaf 15504007363) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (leaf 15235309731)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))))) (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526567)))))) (.fork (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 136905372803301))))) (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 136905372803273)))) (.fork (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (leaf 147497805479605312215908520) (.fork (leaf 147498100627510491568734376) (leaf 1925227))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 110016824881924623630630988))))) (.fork (.fork (.fork (leaf 110016382146554406048989228) (leaf 139104396091621)) (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597)))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026732)))))) (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 110621361578709332567834702)) (.fork (leaf 110620845065368920025317422) (.fork (leaf 110621361578709332567638062) (leaf 140203907735783)))) (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))))) (.fork (.fork (.fork (leaf 140203773452495) (leaf 132507192107241)) (.fork (leaf 141303419363565) (.fork (leaf 141303419363561) (leaf 141303419347177)))) (.fork (.fork (leaf 141303419314385) (leaf 149916247450678124873580752)) (.fork (leaf 149916247450678124873580720) (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124873384112))))))) (.fork (.fork (.fork (.fork (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))))) (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 66528306045013)))) (.fork (.fork (leaf 112434676557187077582389300) (leaf 112434528969722038816768052)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053)))))) (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 151125025727869210456785108) (.fork (leaf 2023543) (leaf 69827109511271))))) (.fork (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 113039213253971786519461942)))) (.fork (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 140204310192311)))) (.fork (.fork (leaf 135805189939383) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775554777) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))))) (.fork (.fork (.fork (.fork (leaf 8389615731) (leaf 8389615723)) (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833459)))) (.fork (.fork (leaf 8523833451) (leaf 8523833403)) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411))))) (.fork (.fork (.fork (leaf 8255266907) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027)))) (.fork (.fork (leaf 16980599019) (.fork (leaf 17114816755) (leaf 17114816747))) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293))))) (.fork (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067180221)))) (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))))) (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 154147487882384119948886206) (leaf 2105473))))) (.fork (.fork (.fork (leaf 70927023611969) (leaf 70926889394241)) (.fork (leaf 70926620958785) (.fork (leaf 141304358969537) (leaf 141304358904001)))) (.fork (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4227341))))) (.fork (.fork (.fork (leaf 4243725) (leaf 4292877)) (.fork (leaf 4309261) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4342037) (.fork (leaf 4210967) (leaf 4260119)))))) (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4243741))))) (.fork (.fork (.fork (leaf 4292893) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (leaf 4276517)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4276519))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))))) (.fork (.fork (.fork (leaf 4309293) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995)))) (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227389)))))) (.fork (.fork (.fork (.fork (leaf 4243773) (leaf 4292925)) (.fork (leaf 4211007) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (leaf 4358465)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4276549))))) (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))) (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4211027) (.fork (leaf 4325715) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4227421) (leaf 4243805))))) (.fork (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4292959) (.fork (leaf 4227425) (leaf 4260193)))) (.fork (.fork (leaf 4292961) (leaf 4342113)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4211047) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4292973) (leaf 4211055)) (.fork (leaf 4292975) (.fork (leaf 4227445) (leaf 4243829))))) (.fork (.fork (.fork (leaf 4276597) (leaf 4358517)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4292989) (leaf 4325757)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069)))))) (.fork (.fork (.fork (.fork (leaf 4440453) (leaf 4424073)) (.fork (leaf 4473225) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (.fork (leaf 4424085) (leaf 4440469))))) (.fork (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))) (.fork (leaf 4440477) (.fork (leaf 4522397) (leaf 4424101)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643))))) (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029)))) (.fork (.fork (leaf 4555181) (leaf 4456879)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))))) (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4456895) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4424141) (leaf 4440525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506061) (leaf 4538829)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4506063)))) (.fork (.fork (leaf 4522451) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4407767) (leaf 4456919))))) (.fork (.fork (.fork (leaf 4424153) (leaf 4473305)) (.fork (leaf 4522457) (.fork (leaf 4424157) (leaf 4440541)))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))))) (.fork (.fork (.fork (.fork (leaf 4440549) (leaf 4407783)) (.fork (leaf 4456935) (.fork (leaf 4424169) (leaf 4473321)))) (.fork (.fork (leaf 4424173) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))))) (.fork (.fork (.fork (leaf 4555249) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4407803) (leaf 4440571)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4522495))))) (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11677319179)))))) (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 14227767307))))) (.fork (.fork (.fork (leaf 14228217940) (leaf 14362001419)) (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059)))) (.fork (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 286739) (leaf 1335315))))) (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))) (.fork (.fork (leaf 11543928876) (leaf 11677319187)) (.fork (leaf 11678146606) (.fork (leaf 12215017526) (leaf 483347)))))) (.fork (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362501206))))) (.fork (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 876563)))) (.fork (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 14227767331) (leaf 14228414548)))))) (.fork (.fork (.fork (.fork (leaf 14362632278) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899))))) (.fork (.fork (.fork (leaf 16107462768) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376))) (.fork (leaf 95668786282536) (.fork (leaf 100066832859176) (leaf 11274772520))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 116559507521576) (leaf 117659019165736)))) (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816))))) (.fork (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 11543207980)))) (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 13087637548) (.fork (leaf 116559775957036) (leaf 11543470124)))))) (.fork (.fork (.fork (.fork (leaf 14698250284) (leaf 11543601196)) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020)))) (.fork (.fork (leaf 136350985551916) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 11677687854) (leaf 14698266670)) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 131953073193006)))) (.fork (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646))) (.fork (leaf 12550848566) (.fork (leaf 13087719478) (leaf 12214558774)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698332214) (leaf 12214689846)) (.fork (leaf 131953610063926) (.fork (leaf 12214755382) (leaf 16308944950)))) (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 14227767355))))) (.fork (.fork (.fork (leaf 14228611156) (leaf 14362828886)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 876603)))) (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376)))))) (.fork (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371)))) (.fork (.fork (leaf 16644530296) (leaf 14227767363)) (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 14362894422))))) (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 876611)))) (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832)))) (.fork (.fork (leaf 14227824724) (leaf 14698578004)) (.fork (leaf 14227955796) (.fork (leaf 131955623329876) (leaf 14228021332))))) (.fork (.fork (.fork (leaf 16309190740) (leaf 136353669906516)) (.fork (leaf 14698594390) (.fork (leaf 14362173526) (leaf 131955757547606)))) (.fork (.fork (leaf 14362239062) (leaf 16309207126)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))))) (.fork (.fork (.fork (.fork (leaf 1925339) (leaf 16107044955)) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971))))) (.fork (.fork (.fork (leaf 16108052592) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xa5a0859905bda3ffca5a0d4c1449f024fc0940074a074b83b380ed0078a078b01e440f2407950797a1e640f3404fe2a4181e11a98804e629954d2282930424924ca25fe16f68fff2995152590a68053503aa01d581dcc077403c701f100f8c07d803ec83edc0fb807de47df81f80a95646800f4352d04323019e813f654a4456f8127279954b410cf40aa7435d235dd0d788cfe03410341c0d280dbe0366036ec2125286a1ffe5481450381d441d4c0edf03b883c5c0f9407cc07cf21f400fa205502a42212f8729e049c8b2f0f3f427294ca9ce243ffca8f807fc03f883fbea1142deda5a0d32a2973151910b8a0bff075d83af81dee0efa03cb01f340ff249fe2a0114ca809384a19456f815c085c604e6251807a685bda1939a5a0867a2a2023118195c0762077f81940194e049c027f02afc2ad88db7436e236e90dbc8cfe034001a080d0a067e034a01b201b1e06cc06938e98ca5d2b1491a73815c016ee96b40b6908ee4327350890b4005a1075b01d700ef0077a079303e581fbc0fe72a0114b410cf4532a024e02afc16ee8d96467f019f88420ba63056f815c05e8604e6251807a4a9682127009fc0fff291b14b410cf4532a298b9500508800748074b01d481d6e075e03b023b1808045402055f8139894604dad457781d3508684d93074f21834089c532a5ced532a82f7537e29c994fe01ffe0550055f94fe4a7063d3e097d4f22193cd2e629f9219881d7e04e6a74353f0425f53a282a802afca7d807a0a70908ef6968219180cf404e529f2a1212868d4e8511de8c9e6995028380a124f5942b894f405fdc53d5291b014042c4e07ac69d33f4ea91b014042c4e07ac44dfbf4e839621ba00e124a6a045781eb10f6c89bfa74d0fff291b14b410cf4532a03b083bf81f3e07f203fc125a083ac4dad49772373d1bac86e806eb81c241c1e08af07ff83ddd099c53ae44dfd3aa87ff81360099c53a603d9212a8089c050e09a952362968219180cf532520aa14e46193c855029c8a2afca72e8c07030203bec0cb80cbba66952d04323019e89b053b821ffe074ca7190abf29c734e0c3a743ffca712878c079394d783cc43ffca7060f4f43d003d3809cd4cbea5a0867a26bf210e815befd36193c8fff291b14b410cf405d403130313c197c0cbf033001d900f040ffa43f4213989b5a843429b101ea599c207ed69b282afc0aeb35faa5a0867a29954f23a968219180cf4532a9e4b0400691b14b410944094703b483cb81e6e0f1f42cc813f809cc4916425f02afca46c52d0433d1393815de534169a3a26fd79c422bca46c52d04323019e899281e2211de8f0e43068e1380a1c384b1da82b06c1c2e88ae0376812191bfc59b615cc52d04323019e8a6553006a5a08646033d02cbc15cd43361ffe0a6702ea81d541dce078d03e281f681f740fbb07df21f840fc4049c027314b410c8c067a0597cf65847723ffc116e045c045d01d241d9e0770077381de40ef8077e43c011a000ed484e62968219e8a5ce52f7055f9129c08e8869043492349d19fc06820342836f80d9806de943552d0433d011d10d2086924693a33f80d04068506df01b300dbc4a1a456fca00a968219e8a7ac166696843279167e0cc6075b81de40f240f2703e501f641fbe07f003fa01fd4093852d04323019e80b3204e62530b25a015bf3b821ffe049c24de926bc93764fb524d003ffca46c528f425f027e8a54807fc07fd01df81dfc079807cf81f781f7c07f107f781fe01f9c8ffb695294a9d0b38499b578fa39f90e8086e806eb838d81bac072e20b30464415dc6d220b3039429aa509bea0d94d47294ea3b3c0f1c0f2603cb03cda48ad46ec937c49a926d7126a0938049bc24d3920181f8e04e624d29262c0b313de61ffe528b293b336b877f410011ffe04a204a301e301e5c0798479b83ce982e2078542fe01394140c04c9470321c110dd00dd7073f039ba548c3ffca46c51bb291d81ff01ff4077e07cf81f781f7c07f107f783f391ff68f4f4503107580b30523d24cda2cd81faecd5f4573810d025dcb12017a68c4fc1b9e8dd6640501ba01bae0e06038a837dc29e00fff292621a080d2548fe11dc88ef47ff81a581a6c04500457822b81eee84864487012010a2d3efa740a3fc90f852f1f4573b13fa4031351c9380499d07e3ba55857b82cb808008fff28d7a33bc0cf00679033d01484148c052505270293c935e49bb27da926f4a3fa84a204a303b3c0ed2078c03c703c981e4e0796079701e611e6c0f37079d247f022ac8dbe46dfa33f80d00069006c3836580d3404e6248b347fd140c05fc0264a38190e0886e806eb839f81cdd2306927251d393110fff28dd947e5934e3fbea39c51ed66a3926f8900c49a926d7126a093780fc727dbae7d0945c3ffc0ff80ffa03bf03bf81f3e07de07df01fc40fe40ffb60ec8455976f6499b46df236fd19fc068006c3836580d34421047ff82cdc1faeba2063b9216e48eee47785dc70fff28e201ff01ff4077e077f03e7c0fbc0fbe03f951b9a6a3926f8900c499e26d7126a0937849c007e3d1b487ff924f03fc43ffca36807f108fe0e98c945d20189352493724ce926303d5423b90c9c8fff28b02281c0a08050603a883a981dbe077103c503c5c0f8807c503e503e5c0f980f9e43e801f4411ec0ca628b0a1398a2c839c4079fa27ec157e518f429349b7a8c4a19f919fc0d0f03530369a8bcce184a2f68cfe03670f8110d788d7a468381a141b760d470324a130918ae83820d4006baa1910b7b47ff819f90d089e48467f01a1408720d370350036dc0da004490324a192118ae05ca4607817a4134c192112ff0adf1ce213da079fc12724dec23b90c9c8fff289aa2cfc0b4005a1075b01d700ef0077a03c883c981f2c07d803ed01fb81fbc07f147f303f9c093849a945bba36591b2e86cc467f01a000d04067e034e01a480d4404fe24d522ded23a8492e6496a11d90bd2176a26330fff2864a27d80a4850f203fe03fe80ec0076103bf03bf81e5e079807cf81f781f7c07f207f781fe0937e0ffb688f027e87a7c3ffc097c04fc03e13444ca0e451156405307597e3d0758607b258e086850f32887a2b7e53a52190193c8550189f8bf1c25dcb120178f8373d0dd28dd6437401ba81bae0715039403a381bee3cf40a78032590c6006320663a1759146c061812d28a6684c7c820a877a175009fd24ea193cd0db466303adc1d740779077b03c9c1f6c0fdf03f801fd0933cca320323027ec0f4a84e52539a2b7e7885432ca19804fe24d783fdc0fa80fc707838139894605ada1d2e0756076382bbe7a8c2afe788413f879d4191813f534a20939431e395c130a1ffe50af445b81d241d9e0770077381de41dee077c03bf21e00937cd0b1425f02bbc09cc4a00021d103a909c24f331daf076a4272ca9a85bda19391ffe4f2e2846a2e3c0b90065603b103b1c0f020f3603e901f840fe807fa05bf82e180ff8c9a84ab6236dd19fc067e284905c6d09cc4a691c3087a8856f942380f5091d42e3704e562870fff2840a24f80e940f1603ca01e541e5ec9bb432302afc15df3cc61ffe4f8b24d793ed49f7a0efe03cc03e7c0fbc0fbe03f903fbc0ff00ffb683722b7c83b23a6302b941d7855f92112835c10ea0b941540193c8fff05b79355c9aa20f4f45030bd346240313f24050bc7c9aacc848421a04bb910ec41d7494005c481b9e86e946eb21bb10dd006ea06eb81bb41bf60e06038481c400e2a0728038101cc81bee0e0f070f8167529e00b0e2801140108128503444c38476d153c0c7f0829232590c300630198f04c9680d01759a0528cfe0348011d908c20632064b30478276c23b90d28069906df049e50900869253ae81a080d6805284285022bc12f68632839b0fff025c825d81eee87c244e78289ca0148cfe034a01b080d9c127948bc81a45210f3f4a0d200d66023b214a108c2050a13ad052027f9cff18477223bd0cfc8681467f01a080d200696023b2e23008c208c605bba12010b4a8cf609540fff9fad0fff0264b3f8d0d288cfe0348011d908ea88c70206211b00f8489761e7a39e687ff849e50d208691467f01a000d8406ce0362045e49fa405d667ea01ec9137ebc86089c060e28f10b7b47ff817940be204b904bb01729192c8f7743e1214f00c52405a057f27b9476e085b802062235808a2bb860b626d9a9f74878c0793cfb8a4e01267815cd3ed2933a4a730f550e9692654f9b27d3924f09264480626d703f1c8d0007aa455f93ea109cd280209cd34fe080084a204a303a580f1c0796079703ce9922c84e502fe12a4c264c29789f288e9603c701e581e748a06922d493c24991201893784dae07e382afc9ef24a300f550fff032313dd917fe0ebb075f03be80f2c07cd07dd03f7c1fdec9fe253a81e9909cc4a012253ca1982a8126dd0875055a1ffe4f5f456f93d9908800748074b01d480eaa0eb703af01d818d00074d4273126d62ea53d92768d269a79843ffc0f1c07c603ee13cc83ef42ded9eb48534029a81d52771d3d167ac43ffe7abd3d3a530c3a9c0ee4078c07c701f38953a3e7e08008414075fced487ff811000e900e9603a901d541d6e075e24d9876087ff812f89d92844003a403a580ea40755075b81d780ec084e605779280008741a6c427083a790c1ab9de0ae204e69e210f8e05734f1087ff817500c440ec603cd01f800ff20ffa6768c93a825f021fa606423bd14fc059a08c8a373d1bac86e806eb81c941bee0b0742c3216b008c20486423b304a909c004561ef50b7b67782205c127e04a0074b81da00f1a0792027f128009dea8434251801e11098286a043512351919fc06820683836f80d980dbb2058909f250d5349d94600af71e7ea10e83c242ded9dc08a67029a014d40eac077403ec928009dc44a3003d0b0b8e4dbc4288553c15c081a22a9e9da88eae07db015409db207a244fdcd7e825f13b5908693b4a09fc4ed19c3b04fe2768cec0a31aca61a0378e98c2e8817460324219252e508c5665a5406f24b8847502e8812794348233f81b7c4977631308ef464f339550b440b4605a3816901d740ef6024101f959cd68a7e274ea2fe810fc4eae4280ca58a75621ba2754c38181c6c49760ab90722039613a780bac860a0563a38fd94be86ea029801cda1b2c2a5a51d41e959cfa4e8b48c8a44781b9e86ee43740377899c20e36071f01c941cbe07ea455b22b1d729845f60800ce7b481121cb11cbe86e806ef038d81c7c06ee055bb1960105e854d9cf9059a267087ea8200333840fd4916442cd038d91c6e86e803750373c1c9c0e3f232c020bd0a9a04300b234e6926bf07a5825f1399525dcce621b9f4e5f57f721cb10dd00e3e20694e5ea72d81ec1115e4ca10f73044e2069279591c7e853203751649a726892989ca04e0e421a45b0a72703b5a500421fa7075389d494c4d7e4200223bd193c9022609781cb10e5a872e472fa60ec0dd006ea06eb837781bcc0725072781d000ddc4159422f022f808c00eee453f138390ab4055802c23338416ae0eef4663a164919ce1646247c4d7e66709387c9c420eee815f488c0777c0af83ac301203ad43ffc9c1c875103b883c5c0f8a07cc07cf21f4415de0abf2518128001e7ec4a6936f0c9e47ff937d90ba205d205d30301c0c080efb03fc21970927886460577937ec187e852e0298014c9be141cd50e7086e806ef01bda68cc100111de8fff26d6a1054082c045e045f022fc0e900768077f21e0815de4dae455f929859b8c84fe26e1a12f817f42fee439621cb50dd006ea03880389c95ea867e4340a1a1119fc06820342836dc0dc006d003242192518dc0629249a03b7913fe04f8429484ec827f1370d0a0337021dac857002a842e3825f0154095ea867e4340a1a1195264aa4067f01a080d0a0db7037001b400c908649649a1070076f52018783c3ffc9b188408074b01d540ec08ec60201124c90c8c0aef055f928c09400074d44fd810e89b260e9e4227018349b2885320296903e0a784bc4d78e4138482d839a61bfc07fbc4026908b94350fff26a603fe81e5e079807df03f399abe855026c0a2b7e530d35f113f60abf260110b8e53043ffc1e9e84fe181e8bf1c6150050107ff935599acc867e4340a1a1119fc06820342836dc0dc006d00324219259269358e1ffe3a6325d001f09982605d642ef4c1487ff83fed9aa80f4f450302b9c5e9a480a9aad05709463303d18541b41a6a702afc15ce043a22610bd0e01241670932d222a9a4e49bb26a3935190bab26ae0ba924ea9a7c48061ce201ea90aa00abf0577914864dbc100109440946079d23c7d922cc1710503017f0921a84c86494238190e08859c03740375c1cfc0e6e2460908412d8efaa209f9276a0c8c4d1a449f01e340f340acf02ba926d462860784421d12a710ae309f2159f345e1b9e06fa37714cd82673124580aea4ce8055f925c80f520f466530adc05615004fe1d31a19f90d0286846658833f80d04068507a3a36dc0dc006d003242192518dc4934079f227f899e28532052b014b429e0b33a460bac1ba2482d4841bcc8de7480781ba00dd413344743b18aa4b901ea6500417540f4489fb02ba9269a66fd32c423a9050a115e0f6f664c813800f5ccabe08ea3838825f01001157e0aef2668a1288128d31a699400c9e6518232dc197407e85c198c2a00aa04cba13b0332a01bcc8de7437401ba81c1c070a265ea1836652c3d9d09fc08af9945040042968297c29e086fa437401c402d4e88cf34e1067e4340a1a1119fc06820342836dc0dc006d092bb0a570297014c1bb6430fd185e04ce76a10f7a44dfcc94845783dbd993207ae44df8154009fd32560c1a044e17ad8d3bcb2941eb9080088ee432723ffc96da85a525e3131810944094603a601da41e4e0798648b22bbc98d284342530a15c097004ad925d0131ad147c0a16050b8d5f516ac8d8e46c7a33f80d00069e0354836f80d2206dc032d211d59652192216f6cc380c9d4c67028084c88477a38190e0886e806eb81be80de8db1e1ffe4c5847db03eec1f7cca61631ab2e01d31c92981ffe4c5207a701e9497ee3d3e16f6864e47ff930401ff40efe03f901fe01f9c85012610210d0953692ee42b80373d1bacc14203740375c97004ba006fd837dc29e04c311a3d019210c928666196905515176d30aa11de850a051f02858142e357d42493d0385bdad1e80c908649595922ebc3658868006a70363cf3042b9c5e9a30a8181e83ffc97003a6325d001f09982605d642a0812b6575c100112ec30e5099108ef66052241c1df72fde08683a3995370c9e65fe2301c0c080661032e032ec15df30060ae129865eb20c3f452b814b80a612b6297c20aef064f32fd9197e4b8095eb08ef464f2e7110b4807e5420032e0074c6050125d001f019706853225c32bfb90e588e5f4374037781c7c06ee8cb308ef464f210d095368adf1d1ca16900fea07e549772373d0dd286ee60a101ba00dd40dde03f532e001c7c0732072f92e805fdc07c065d1928f42eb423bd193c8fff05070283c0a100ea703b901e301f1c07ce07cfa3e980f4087c845778140497004ad91d3181f25974007be65cea4bb90dd286ee4375037780e640e5f17f712e8c0bac8635970b061404bb02a797f8c23b992b42f0f81d1040065c1a14c8970cafee439621cb51cbe86e80375037781c0c0710071381bb8971609d664bc04c88200212b00988082f446f89eea24a49638256817e4af1d28e496e62fee92c7064e433f21a0519fc068206b3036381b5c0db703700e17c0c9286667405072c472fa1ba01bbc0de603774490832732d091b7c8dbf4370233f80d00068206b301ae81b2c0dae06db835780d7206c906db01a040d580b7a45bba15c00c908649466f12b6411dc8b7b42da2145809280528450b818b9139c05be02ed031e909e2896e02a4810310870155a95b84a6142b812c9511dc864e451f0285c0cb49a1045b382ddd1b2c86cc467f01a080cfc069e035481a481b743a630324211d50c72066e0637811a8124ce90268f44b2148fe228ba579c2ded0c9cba6303242192595f4065a4315055150bd005e902f312c0c16eecb0b02da2d2b469920516023aa137136d61a420d9086c9467f01a000d6c06ba034a89060a43c365d0d9886800341035b80d240d77023b28deca43c1939145c0cde02942493c5bbd298574c6e8e60cfc8cff48fe233f80d00051606cb01b2602dc10016150303d0264212e8105e88970467810991bbe86f0437401ba80df40de737714ac7256b228ba56bce98e0a1414c9bb64e98da22c193995988a16050b819695dc6063805bba1b3124a019220a50b07006b3233f80d9d257616f6867e4342233f80d0a0db703680e17c35bc192211dc8b7b4327219f919fe86814342301bc19fc0680034101a141acc0d9606d7036dc0d9206e003680e17c0c92864842e53052018de20c80c5d072c439721ba01bae073503a00403cdd4529cc3d0410e9fd6c10d254843ffc116e077003bc81df00efc878094610e064911c04a8573341f832723ffc950886220657032bc0ec40ec703c081fe80ff884e594e74a7d450381d481e2c07c607cb01f36535c3ffc94e8844003a403adc0ebc0760476301396518421fa0ebd29a51e2c07c603e681f4893808646033d10152530c1834b144e7110f2407d907ef81fd0933c867a2519813f80aa1288a1c7c8e3f437401ba80e580e07071b916285b78373d0dd286ee437401ba81bbc0e06071b038f80e5006f907278397c132c84ca651e017598176097602f8817c808e0055c455d22c9814fc167a0c1456820c140bc7158f061415bd0e06438221ba01bae0dcf037a44908323405384fb49f8a3d8c2109e7d0e70d14ae052e0298014c8201e94df03a021d091bae0dde06eb037e9ed2d08410cfc8681467f01a081b2c0db70370124a4324c2ded0b8a49a74597928080f4c84e51e7d0e70d14ae052e0298014c8201e94df03a021d097f5a8dd706ef010d01bac0dfa7eff04e6936f05762058304be4a2c12700b3249f94273015c64dbd1a003d343ffc09fc04fc04fd126ec937a49ef4793126a43f8c3ffc93c00ffb43ea03ce81e0c07fe03b283f181fee0f0707f703ff8933a055093170fff24ed01ff00ec0077e03ef499a820023279900c84a204a3012900f180f27079703cdc0f1287854272817f009928e064703a1ba00dd40e26073f01c4493820cc7451b39e1850faeeca40307d483234138a4030f0687ffc9b2a4030fc687ff824f81e5ec8060f390550021d3f65a4baa447a057d1a003a6c3c5c1f3cc8061f4f040047ff8209c92761d86900c3f1e8d001e92900c1fda900c1ffa900c3fda0cf525e60af049a2421a4975a3d9125d03da43c9c0fe4c8061fdd4806027287aaa44a484882cc015c40aa0496683af2f1f473f21d010e8486e806eb837781bcc0dd606fd4808856fb14382cc015c492ccf96208008fff025102518128e074c03c603cb80f308f3703c823ce982e207854503491082ccc968825d16888989864e82809b8ea4b24070a4380408a057c127248ac19390d2c8d2e434101a14925c966e6496a1b88988c15c492b6849c1d243a63a3b51022820021329132cc1c0425d012b080641921829019260ae3253e0d2886964697233f80d04068506db8367c0dc40649649a0648a4a68424a063c2ded0d288696467f01a080d74068106cf9d49a039260ec2044872c472fa1ba01bbc0de603774159a4030ff7a4030766a4030ffe8292829380a420a462456411585bdb24c032743ffc92541d8218ec063982890dba0c910b7b46cf90180b37520183b2d04d8324419180aea49142491a3a5a45f522f90800893e0251025181d9e0f1703c703c980f2c0f360264812700f0a855091570c9e470321c11836c1c16161c48c024860f1fa4600790824e02cb891988bf7059b923480992078544fd015e091ac843408ea219f919fe868146833076519fc068003410341c1b0e0d96034d035780d2c06e003568361822ac11792474a1cf13677237e11dc864d4326218a418dc11de4f4e812014eba08d639bf0e7b439f2375c0dda06f4073701c74116cc1670c4347b20787214380c1b05621c0c8705437401bb41cfc073e246148ab03c2a17f009928e06438221ba01bae0e7e07371084515bed07e166c48bd024e48068200224f809440946025203a581d9e0f1703c703c980f2c0f36024e122a917ee05fc2455878588fe386184fd4897a45081398099207856451231988294850e7121489f1e1d0e0663f60705a3d9210d013f4489742bc105290e7c902d22c90598021d112a20ebc3ffc900c076003bf03cbc0fbc0fbe02cc488a853f015ca04e5218c90ce8adf2441b0759097c09c690cd0fff0281121e590940f4f6433321c082cc10d008c8c15c87ff815c40ae042e307a7abd3490144828486812ee839621cb91cbe86e806eb837781bcc0df70377415e82a841d787ff91de43d9426fa403c10d09084485307ff810e874c68f4f4340a28180d0446af07eba2b9c5e9a31202405108587ff82b7c08740f4f4503120a117dc0bf617a685d685fd84518db843ffc1f9c8b2e2420a26f8900e843a83ad050207ff9208890480f4f641a22fb817ec482042eb2e98d83b28adf5e9b482942ba1072d76b806e806e781be8378ab03d037a27c4e3bed084515be3b5c18900c0f63bec27e80875203a0868481747ff815407d6e8adf02b8015c485c60f4f57e3c80a87ff9203c1e9e855020eba2b7c25dcbb5c83a709fa02a8113e48984415779db0bee05fb05d682ba1bc5a0be41d68200233ec8f448a670537029bc0a700755075703b9c0eea078d03e283e380fb40fb607dd03eec0fc207e2040f810480ba047af0273015d63f441ba00dda0e7e039f3effa3e001e890bf80a0623e8106ec83ae8598021a0e98d0cfc868160ec833f80d0407d646cb01a580dc011560f350e2610c2c352176190b2723e6106f074c6fa3e0cfc868160ec833f80d0407d646cb01a580dc00b3608ab079a87d7d1ed00a04433560dda16708f6a0b2703eb23ebd83b23b7b8ef70b3783770bf7021d41538270c17c833f30330340c2b7c0aa0057002b8813980b3042e31b80a1e89086805fc1c198d485a0fc32798efc8c070302019840cc4075e075f81df01df607fa23c722fdc0bf80f4e619aa2b7c0ae0057102cc42e3a0b5818790e6a87384374037781b9e06fa037b0fe01086812ee08c883d3983ae85988b0505508ed909965ceb04ca84fd04750de4c13860b94231823a410a008e4058802062106857fc2dd9230688d70497a11d1109ee84a8ba605988ec3072c43972397d0dd00dd706ef037981bee06ee7f014632234ca10d009cc0c9e63a821898189c0cbf033001d900f0407a945030c4890e78c5b81cf7474b445b81d240ee0077974a508ef464f31cc08db68b3f02d1016901d6e0eba077b01e480f9407d907ef81fd00fca87a542fe028188cc43a634340a15d40d043ec4037010c6c3f5423bd193c8a0705070283c0a10050903a903a9c0ee40f1603e303e580f9a07d203e421e810bf80a06237222b7c0ae2057002a906d78729a8b361ca0110b874c68438021b11250115e07c943d6219f919fe86814683242ad132c87b661b4a33f80d0006820683812c4094a09bf03962343c0d4c0d6606c7036581a2e06aa036301b801b0c06e808ab015e40e6a0620430811b9c0b188b77604f87931098c787409b88a2785193a634340a15d40d04394d437002cd822ac3ea80f9346cd42fe0435523c4074e039621cb91cbe86e806eb837781bcc0df703773f7f8200223bd8d7446be450311aed08bc08be045f811800e90077403bd11ab915bec9d20f4846b8456fc3a5925339c4876381e05d3251a6c8d68844003a43a53a35701d381dac0575208ec5da8370431ba355a3a980ee2e712494c39c443b403be81ddcba63433f21a050aea0cfe0341101481b2c069603700e7dc777c1d580ee8e9468d1c875403ab03b980f8c07d907df81f800f4284e51d1cbf65a343a22dc0e92077003bc81e008d001daa8cfe8622076381e040fa407f403d421395ce2519e48ce08a07075301f288b623cfe0880074803a903adc1d8c074d4503013947473083211de8c9e4273119590b4405a4075d03bd80fea07e543d2a17f0140c41d7456f9011c892812ee0da0a10010e5886e8071f069c10a8408970ac908ef464f318d9141c0509075381dc81e2c0f9603e683e980f9087a060eba17f0140c0adf02b88e535166c3940202391250115e07c943d624bb8878607b65d10026fc74230a3283ae8adf02b8815c1b80c2ded0c9c84be2311217140b8c0658075d83bdc1df407cd07ef81fe409cc4235421d45fc84773185111fe0a0703a883b7c0ee207c403e501f400fa2394f0273117f1f52518291d6e077903c901f640fe8043a2261015d489c7075e8bf2881703a503a5c1d9c0768078b01e440f32079a078f210e809cc3b4e60aa02b7c0ae3048289ca45f443a901dc00fa50cd68bba04e602ba810e811dcc5e9440b011700e920eff03c04256925302ded0c9cc5df22f0a2e3c195c07628afd41d742813a60831103b1a0ebc22dc0e900781866b39e345f38435548b4072c4a153f7f82b8c4a6864f22bdc8b5e8622031303138197e0660076301d900f00078203cd01f440fc00fe703fc816548b66c202456f905a48b76043a0f5305fc05030c48064b41ba01bae0dcf037d01bd1fc0515bc0f5284e51d1cc1d7a260217f021aa872c43972397d0dd00dd706ef037981c7c0df7037711651140e0751075303b7c0ee207ca03e803cfd0b2a459622c141d7821a01399fc042ded0c9cc57945c7817200cac0cae03b103b1c1dfe078103e901fd00f50859522c0210d009ccfdfe15be0571812b04e60577827e884ca4164429082919566515b1167e0eb703bc81e480fb20fdf03d2a16540874450642928293a08ac23b98aac840a040b022dc08b808bb047d81d240ee00ef703b52165483e804e622ada10d1fbfd156515bf14fe3fd284e1228f8ed78477314e908100409022001104088408860443823f80e900752075d81008080a047a03a6a165409cc44c1229f22b7c0ae20570824143251cdaa13848a3e3a7a16f6864e6295217180cb00ebe077d01f340f4c8595027311304157e0aef1fd2b0552171d13cd137c0a4e228f21e910b2a4332456f815c40ae0043a84f90aef5e4f0b7b42ca914410a68053503ab01dd00f8c07a15fc0210d00aacba3d6068c4e4a27ba138408744506474b81da01e2c07864a78015d55fcd130889f2057517a19076486323e0443672367d19fc068206cb01a58f38415c40a750cda0f40074e076b01e12275513a00f4207a003a703b580f48078402ca8139889823a397d6f0b2e227130cc90ae00adf02b8c2e3827302ded899c44c9449f812801d2e0768078b11304098086a04351233f80d04069406df01b3022ac09fa82dd075603ba01f187f0084348175043a1c31113080aea427c20ec90c66021415c0e8a410d1fc04139811de8c9e618aa2c9c891c8b3f02d1016901d6e0eba03bc83bd80f2407ca03ec83f7c0fe844a544fb028180f4a843a2104ae4f815be057085c74209456f815c00ae242e303d2b011c25dc4492624a026593682872c437401c601c7c448f52dd0e06602707048987906f4492c10025e40100286c88adf02b8815c084f44484223fa11000e900752860d08b703a481dc07102b9c4860904004477a327916de43bb17a1909f16e028a06050382838141e0508028483a9c0ee40f1603e303e580f9a3940202381eb125dc08af03db226fc885c1280094585c488860443e222801675161c444b429e029e82a8a840c42f282138105e84ac0ac48e794af1c1ca10e5486e8037681cb1ca741f25887e8694467f01a4008ec847544638103108d807be4320bf1d8cd792798477219f90d02c3694de8033f80d044094034801a5809008475446b04c0c3df4154487d7109609f843c343df21c1126063f1006eb847d81cdc6cc208008b7b45b784a0025161712220421a4119fc0694036711025161c0a8e0547816750b94840c439421ca9175c0418037401bb4105e872c0382902ec2eb50252203411d97bfa11d611dc9279424021a410d228692467f01a000d040699035c01b081b7c0daf035a045e4536e275d05bba2d3887e0885680bf0b7b4206215253dca85be0c590b6f033f233fd0d028d0661b4a33f80d000682068381cb10d2006ba06cb0347c0d5406960370036180dd01156070301ca00e6a10ab42cea1881115e04b10587018400f6c917904df90f0c08ecb88c05bba2be88784155a09f90a3211dc8475602d010b00900c056049304dc821a02a98875e43b221d9a1f181f2c07cd875924a67103077403bd03bea1d64281c1d4c0771710343aa425f4283a1d2b0e8d1d2e0768078b39c383d001d3a13f4100111de8a060daf10e60494c39c4422f022f8117e046064e90b6f075381dc8087004361d31a19f919fe86814683233f80d00068206838361c1b2c069a06af01a580dc006ad06c30455886d2872c437401ca00b3a8b0e08bc81cb10dd00e06039e042ad115e04b103db30a510c5231224637019040f7c8a27027e0273827946d050e088dd70737046e17a8d0d6d140e075203b803c580f8c0f9603e681f4a108d0d49116e074803b401dc40ee8077a077d01e06108d0d3d0eb80ec7844b0b7b5ce210d20868885c5077b90cd43d3423b9101e08fe03b1424ca19910cf11dcc07c407df81e858632043a863508ee619ba102808b80eff84ad4334849b4319155f043a83af064e4657c26983bc01e440fb00fe60e6f21e911b2c86cc467f01a080cfc06ce06bbc30a82d3014e80ac08d7e46bfa33f80d000dbe06cb84558c1744559f5450c5c5bdc1ae92438428a0a6805350aa94303459f83ad80eb8077803bd03e581fcc059521848e93dfb2ce185f0242b7c0ae205701c40ae70c086909f284e48adf0597109e80800857102b810b891d740ef6202390b8c0f4a8a060977107b821568996614b8e7590c98872c4396a17c40dd006ea039a81c080c408c2f08a7010c44bdc10e97a1c100111de8c9e6141a12f8140c41ee2145a281c141c050903a903a9c0ee00772078b01f180f9a065e1ca01011c0f5892ee0855a2659852e064d43262e7590c520c6e02f881cb10e5a8e5e437401ba80dda073503810393c1cee07240310222bc15ec061008a706e380f6c897b43df21915144e09bf04270219809f80b0e02c8b05e416bc42a10206210e08b54193919fe868148fe21a000d040a46050b837380dc05b3a0e7886e803961bac8f4e81605202c8472047309d74139c04f108a707be9b80a6e90086810b360eea1ba01bae0e7e747524a6213e210d084fa043a076b3881821d07a097a181e8209043b1c0f0207d203fa015c40ae039c31ca8412083273098d195e0762076381e040fa407f402ca8e70c0f50b950104d2138475323d9a11dc8b2e21049089484a2840a040b022dc08b80770077b90959140d086a0ed4843a0ff4a1384733e3b5e844c424c43a403be8845b075e11dcc2364204010240882044204430221c08fc0752075d81008080a047a03a6a10e88418b9bb1cdaa297c09c239f51d3d422e45bda19390b8c065903e681e990874f3e27ecab94f20ec810e0086c043a03c201e842064281a10bc100111de88260220012100e920e97075301d581d7c420282a74217445b81dc1ce1d083d0e90076803b881dd01df441d91d31c1d7a100a10d07eca88ee423f01d49ce9c3adc0ef2079203e501f641fbe3f9d60ecba63a0fa907f90f9ae70e83f88752738941fa4503b9c4a0ec8e7111e2c07c61d31bf9d83b841e582d3014e8404c8aff48ab2423c6c3c38190e08870543740375c0dda072c073701cf8f4242b988094099645731012837483b091ceb10ab8382039ec2156b9d6132d06814e9cbe7c82cc403987ff8139809c83d3e1b9e8dd643740375c0e78074036fb0c96427a09d78200238181c6c1b7a44cb2132915768aba472fa109410ce434a132c84ca4256bcf79daa1b41843f41b0864f22ad91c6c871c438ea1ba01bae06ed073f039b80e7c6e0a70ca8e36471ba1c710e3a871e437401ba81bae06ed06ef01be00e020e26073b039f81bde07110717039b80e7c07060310242ad132c8c9e60c50331d19cc067608f6a1931192c8b370274813a809f0921608e308ef464f232d8143e0630189121935166e059c0322a13d009ec31804ddc8a66825f41728273102aa0a941a4176e08cfe028a023581aae06ae39bf09fa82b70fff03cc233ec79d4165482c279be0ae0af261ffe04e60ff10fff02730ffa85630abb82fb017e82eb4166082c2150e75570adf02b8015c53a74271823230546710f04ce0aa005987129111e377115b10c430adf5e87415402baaf4382b801661f2c415e2038453c0116c84004477a225808981030105f0c660281064d85bda19390c70063a032d218a82e5503910d9c8d9f4368233f80d040685034801a580d0903a61ffe04fe1ff7064e45bd242e02de42b7c36b2b8730374388882fc01870186c0c3702fa15588348234991a4e968b467f0341c0d0a06ce06a301b7a072cbd0c1e9cdc060c82273e0df48df746fd21ba01bae0dde039a81cb8c19c2ded0a420a4608ab247a423f80dbe437021b8519fc06820683834dc0d740d9f0d5e826190984aa3d42dd103f5083c094f0f1d055585bda10310952842d05db8555837d21bf170fc86e8037681c240e6a0708061fa30bc17ae04ce0a40a2ef88fa41658d3641651d0a411d511ac388f090140be09850b7b43272c5240c928648431d018e00b94862a032d236f90dc086e2467f01a080d0a06900340ba158306962a835d235dd19fc0682036640b1867f01a081b2c069603701cfe85bda74ec74901d5005bd216f125c88cfe035d1d4985bda19257400192212ee42ae14ce075603ba01e380f8c07d903ee03efc0fc102ba0ae0febe09cd020209cd01c209cc409b45779025d2044872c43972397d0dd00dd706ef037981bee06ee08c8bf8085bba16310b5484c60b34463681308adf02bc3fada038100e50ae2e97a0ae0bd0e11dc8b7b4327211e0118c0b4f1db9a11d916ee86904348a16d119fc0680064f81b081b5e1179202d21768316501c914ae052e0298014c8201e94df03a021d091bae0dde06eb037e82322fdfe3978405037b33875711b0b7b4327219f90d028684467f01a080d0a0db7037001b400c928648462b831598774315c2e5411a82316047548b62ee182da0b77846302d3c08ec9ee215ff0a27028b08de82cc87d482cc8fee827282818f9cc1398397846460dd00dd70396039b88dcc3819760e1c120b3448961b9ea45a4374018500e6a18827c089e770367210313a440cfe035001ad81b2c74da1ffe3fad07fd01d841dfc0f2f03cc03e781f3e07de07df01fc40fe40fef03fc0fd341ff6c02444df013903cf03d3e1ffe401f07a7a79e109c0bc861ffe0a061ffb22fd817dc3eb702eb23f390e58872d4397239790dd006ea06eb81bb40e200715039e01c501bee0740070f853c05e3e3ed10477a32791ffe3ec107eba2cd818cc0c974320818f8198e8a1f05332e7740934147a7fd6af1f473f21d012ba086e806eb838181bac072e09773fbe864f23ffc7f7a84fc03e12ff091b9e86e946eb21bb90dd006ea06eb837781c0c0715039401cf01c4e0df703a00397c29e03fc91e7a032590c64063002eb2331d12ec0a3602652f3d8264c327918cc3a28064b2132518fc04f6207312ee05738ed70607a6d06367e132a1ffe3ced1da883f391fae8b36086804bb824e839e0439f2ed890dda1b3f7295069406df1cfe82730fda47f403fa31fd28fe750fb807e07ecb0bff03fcbf65850381f300fa2fc260f180f2e079bbf099fcca3c580f2a079a7de10c9e5fa68fdc57efc3f6545d381898189c0cbf033001d900f040ffe467d817f0140c0c96439e239ed0dd00dd706e781be80de812ee02ba9bc585779bb8864f21748180e06040330819881d7e0efb07fba33ec0bf8061e42baaf599fb60fd951e9c9e7842702f3783d4a79e109c0bc761e4c0f9607ef03f9df78423bd193cbf09450382838141e0508028483a9c0ee40f1603c601f181f1c0f9603e68fd340fa8bf4a42fe01e813cf084e0045787b6833d013f879dafb1e19f63f42450301e813cf0857502708e5003d64fadc0f90bf3b1f988fcac0f4089fa7e6506904349233f80d04069406df01b3022ac1e6a74c3150e2aaf05251d10011d90f928461059b389d86330578d095a0aef1ca6a2cd80f92ba0503df2fc4023ec05d6522d04bb8981c10017e2009ef48fb013e10974245a0234820bd11ce84ac02308560c4eb438991c4e86e80375038180dd212ee229d3ef0449f03c5c0f1c0f26079381e587d6e0f1f5f68befd864f22cd88354fb047d8e0790479d22cd819f60ae61f7881e150bf80a061d8492069c301e789f6e22cfc0eb8077a03c881f600fb41cde46cb21b3119fc0682033f01a481aee155644fd013f80f48be050fed3ea4475d03bd80f2407ca03ec83ed81fbe3eb703f2afb410a4af42a0aea3ec103f52fb1c7d8807a54f3c21380115e1ee616f6864e427f164587f7233ec0bf8e96e16f6bea61f5422abd155c8682054702a3c0d020d9f39c33ced5dbd8149421443e7c0557a2ab97c088a7a03672103119fc042c06cb055b4473c1a580d9879ae0d74b9fa1aef0b7b5f47a299c0a68053503ab01dd00f880fb708a0015510d7486bc467f0341c1b7c0d2608ab055510aea1122710304004477af961082c045e045f022fc08c0076803b883be87cf289f604fd013f81dac8f07467d84789f3d41a05202079d615dec9d279da0eee5e85054387ce4baab42702f34876b22ded0c9cbd0a1d20854381dde9be34aaba33f80d248d264693a1b680d040d07034281b300d7806de02de22ab97cb43dab1e0f0cfb08f13a5a8477219397bf88ea603c501f141f2e08f606530f9250a4a0a4e1ce203cfd3c90eaae7c8e89fa74a90abf1f1da19f919fc0690035d036381b2c047645bd22d5915f42abe7c2604765f1483cfd15de1be34aab2eaad19fc3e22427081b387c380f5747d3a1834089c0cfb5cd71be3467f01b382aacbe225f0e0f8147d3c35d91aee868003410363c0d98592e7c088d77435e21a081a0e06cc06dd82de915f619260d20869143492349919fc068003410341c0d9c0d8f036601af016f4be0416ad0cfb74b90b7b4557a2ab914f4053c0206215202e54231ca90cf69119de0a570297014c00a640cfb067b833e8201e94df073f21d010e8486e806eb837781c0c0dd60397037e87bb43dd5475f03ee815de1bb8497701e99411284e1027001ec57b8a1eea09fc16b647e381d985fdced6216f6950e055f8f70d1d2e078d04038170415de1bb8497701e117a129fa6427081e190c1a045429470b7b43272e9047ada15574df1a1a491a4c8d27467f01a081a0e0685034a01b681b7c06cc035e01b780b789cfe02ba82ab97b4e86485787817a019bc31ea0ecc376c70650aef5e890b7b5e7c0f5d07b348e9703c681e50100e05c11ce1bd1f85bda19397ac03d6d1eca0f3b5ec8c13f82d6c876673893d0a0a870555d37c686924693a33f80d040685034a01b381b7c06cc036f0e2c439fc05751ebb8f5e47a6aaf0f1e9a227f82ca6cc1e0ecc96530e9d04004477a1115ce1c2ded0c9cbd6d1eb223a5c1d7c3d680ecd0b7b432721e341f740fc7433d013f82a1c3ced2c890b7b43272f525171c0b7e032883fd90cf404fe0a870555d0d22869246932349d0d000682068381a141b5e06cc035e01b7816f48aaf4324a15f031742ded7a643d231e7d05ad879da3d0a0a8702afc15de15574df1a1a4919fc0682034a036f80d981cfe1e9a0e6f1bf5459205e1e3cfa13fc3d261e948f3e82d6c3ced1e8501fa52c903d1a0f3884fe1e7d3cfd85bda2bdc7a3a880702e082bbc7a1607845d331fa6855f82bbc7a1616b61e85054382aae9be34349233f80d04069406df01b3039fc39bc1bf525921beccbd357f741485e80c2ded100e05c103c223c3d09c07e9a090c844d74070678033c82918149cea860f388784433d170997f722bbd7a6ced4de76425d82eb413a4130e27be193c8b6f063f01904198e859d0318064d9dbdbcae82002929879468a6e0537814e00a72078d07dd0207c0facbb7b1e53a12f80bf80a061e572291c0a4a0a3f0291013f01efc88ef455f82bbc2cd607ae5a1f8e0f811de8c9e4a780f2dc79700cc7473f2ccc10dd0051a071f01cd4090c86204226815916d2e856e02d28d83516f491ef6cc70a36684f0630060b85a4d0c42844d039b2daa10dd40def08d112800945811d921440b7a446382be8f9d41e893cf084e102baaeef9e40a17f021aa872c4397239791cbe86e806eb81bb41bbc06f106f301c400e2a0e8606fb81d001c3e06ee0a7802bbc37708502153a823bd193c8a665e418331d4afc3b57090d0c9e465b33c69ce20140878368c9e4577872f078581bf91e2faf1b90e58872e43740375c0e2a073506fb8188129e0595e08008c9e5dd3af0b90e6c8e6e433a014740dd40dd71a8ea1c001cf604210b640c969e2d8f14d0e7891731cf70c9e439621cb90dd00dd7039a81d00204c18860800bc2e452b0f10c0c42916942f0839f90e8486e806ef037981bfe0dfa025821084ddc41001193c8735439b239bd0dd006ea037681c381cfc341346f781c441d0e0e2f0663a10844afc0630023409fbc64b4ccc0684a45a6193c8529050f813a8784c3b80198f0b6f1e0f21cb1374886e8039401cf073c81676774e8e6e4f89bbd29e0921cf11cf686e806eb81cb01cfc0e6e057791698477a327916de3bd3439621cb50e5c8e5f437401ba81bae0dde06f301c540e50073503810389c1bee07400377053c015de3b960ddc218813748862142cea305c161c0cc7433b03398184e0c2e05332325929040a1e0314813a0090c89ef02490edc87716bb730477223bd193c8a1f050f0331d090c866d024901201230606944697233f80d0aedf6778cee6616de07354737239bd0dd00dd7037681be81cfc07460394838bddad42dbc15de3b961dd3a1cd51cdc8e6f43740375c0dda06fa073f01d180e520e2f0a7806df50b3a863e064b218c80bac8c271ceda14a4146c3ba45db9011847716bb7b08ed062048b4a309cd9b41cd50e6c8e6f437401ba80dda06fa038701c441c5e14f02b733b8105778ee49757687a642708ea643d8cee4113f4ca827716bb7b023b21184770c6ea21e8c8f1e0f3c21384733e3d7a0e6ca5b20375017590e22bb8276cc8e7e437401cd5dba436580dc4484e0d208692467f01a081b7c06cc08ab157485779ba89db816d5827e027e879f423b90d208691467f01a000d2806c20362012010af47a76193c8cc742890d0d8873c1cf10e7c86e803768373c0e0a55f61cbeba3f36d51b7d5cf6859d89771bac8477a12740934299a70dc1c1215ee24a6769d3a207483050e025504d582002eb7914dc0a6f029c014e40f1a0fba1d9e217f00f449e784270813800aea07ae47b7a540578e4ecdc0f449e784270859ac3d7412f8140c3afa452381494147e04fc07bf22bbc18cc3b0307d7ae89474b2bb09064b231b818fc3b0c473f21ba00e50073503102184076308cfe06cb02de90b4a08ae6aa30b7b434a01a780d8406c51a7b015e43dd0058c5a19a10b40bd425be193c8cc745abb54f839e239ed0dd00dd7073f039b9a0fc2c38166c107b1c4c219350c42873c460b81ba1d784ebb074820faf457782cd820f638984310a305c368a0c9e4727039f82456331e22acba2006df23ebd19fc0b36063301a400c9a8476473d211840dd407260b0d3a6b1d6c227d813f439c40577b2a085bda193975388678033c81484148c0a4e1d5fa17f07574baa1430001808180c0b7e03d32eaad0cfc8cfe03530703574ac09a6422425fb9d5e07a087440e96273881fda0f4d0b7b4327217f075428600030102df80f4cbaab433f233f81a6e06a00e06ae958c5046fdc130c84c24e0ca34991a0e06bc055722abd085a78460c9c865a48fe036f919fc6f8e2a1c3a881d4ba2bbc74b8e6f2157e0aef1d2e01e981e769be34aaba33f80d24869406df01a080d981cfe028133e585bda1939097c399f055f8555d0d228692469321a000d040d0706b70363c0d9806bc05bd22abd74da8600060302df80ca207b1429f22d5909c261023cf088af298b07941d28212f813f41fb242708e67c3c34e7103d4410e0086c103273c41f2611dc847e73a7057017a1ba3982fe39c3850339f685031be984578f6f9ce207cd87a3c29dcef54e7103d54e71079fce7103a6ce7103b54e7103d0ce7103c241de00f2207d80e6f236590870043623e3067e4340a33f80d040d96034b01b80e9f4e7f1d1ac25bc26e437780ddc4bba16f6853503ec114087371304856f815c40ae02fed681f150e0aaa011d508ecba14423681a5108188cfe020e836580aa8858a0b790c6602568470864b42d7c0a8805bc436621a088a2c1484148c052505270455923f80dbe4371233f80d0a06900697011d573fe11da08321032144e3a05434821a450d248cfe034001a081b1e06b403660cc28294413f008dc11d6119c12464262062e191d0bb65ddd08ee4da486bb024041a410d248cfe034101a50f36c4558f3542cd9ca6c2bbd78e44751165c068148fe21a080a4206963ceb0c9e42968287c73b68cc7431f0309c192c86320bad063e192d1cbc37b10b3672ab0c7e13df064d4326218c8828c23bd0a52496a11de8c9e453322878143e51da0c9a864c42f8918484772102008120440022081108110c0887047f01d541d7604020202811e87382857562870aef17a6b41b83a6ae6c10b2a39bb1cd0b9b58306ae9382d3014e80ac08d7f4340035d8557ce5a822ac0aef1251827e939cc3abd73328b27059b01d6513f439a10f410e67015cc9cea1b7c86e0467f01a081b3e7ff209c20e9e43068113815deb9ae16f692d5096e1be09caaa2fbc17ce05d6439621ba01c7c0735055f82b9872c8059803272e5a822ac3977061fa94ad181c060d033683a790cb48a170d97a35391a9e86800341035d81ade0aaf429f227e8ffd419390c20168746178e5880cc80e9f45bd2196916ac8a2e06c726dac4dbc36f90dc08cfe03410367c13f47ff209c22f271d3d0b7b46cb21b313fde8cfe0341016f80d3c06a90351035dc3ff4b954155f0575729b0bb7051f827dc32e0130208741ea208743cfe0e0a6eb27158e526177e05e024090705099508ef464f2e4cd726a389e450701425ca0416600874e4fa0c1a044e2ce70b7b42b88e1893a760a4e0a8d075400b948a762af30c9e466338c082002e494725c87a5497738fc9c93873090f409b46063306eb1244e193625dc07a036a704be1c7f210d02322390a1c758e465298a84e103d606ce4185e1882722c391443e69cc283a881270e6ace38071bc391043a91cc2824e06d4d0f8c09fa02cc0e290f43c3adc0ef2079203e501f641fbe07f403d821384093809fa02cc38a582002e3b171468c66046781935105e873c473da1cf90dd00dd7037681cb01cdc0705038e842d9c6a4e3a90fa4730a71d08752710338e5427081eb1c40ce38d140e730a71c287cd710338df478b1cc29c6ea1dc0e6141540710287c61c4ea27e80938046102cc010e9c60c3adc0ef2079203e501f641fbe07f41c51a1ec171761bac023081ee50f4a89bf04fd010e8093805981c521fe98477a327937bc85a202d21e568310a18810c2a107a42eb239e9177e05e0037501c989024754037c68b7a42de233f89724373d0ddc86e806ef01cd40e780e5f2387202e5c3138958477a32790b440b4706331e5a84e39bde8477a3279141c0508063311b58310241ec1f5e6ce60ae0b5fe70c41e7842b802b7d6bfc46cc4ebc11d928fc11d62322e20611dc8476423aa231887741be8de2c373d0ddc86e806ef038d81cbe466e70ea387e1c369bc5837d237dd1bf486e806eb837780e6a072e03a1130486eb24a3086fc37990de886e806eb8373cda64375c37a437990dec86e806ef0373c1cfc07380807a4938200229b814de15720ae2781610dc596609c0bce20c9c867e4340a33f80d040d6606c7036581b6e06e00324a19210c540c57032d284c419bc2dde0a5c100f4af904d58299014b409aa870943852385d0dd006ea0376839f80e6c074514571321837d237e90dd00dde039a81d09a0fc6af50d04069608490dfe1bfcc22b9a8ec32796f6437c2421a0dfc870328bff030281e540fb807fa05cb82e781e9c8ff744fd8df1d1b9e86e8071f039980e6a12ff45ff21565b68c2ded193c8cc7473f21d010dd00dd70b5b01c241bac14f908c88df74115e380345c702df80f6287a657a181384093881de6fc48b7b4a628dff50b90049c41550b7b5bfba201c0b82df7e56a06b26304298665e862089577da424924686fc608008c9e42108df60198e874046eb8375934541ff80f380ff603da21ea909c2049c17a19e7883d403ced0f08cfaa5e0222fb3f4d0b7b429a81e855e86450267d43cee193c8bff0603818180f2a07dc03fd02e5c1e9c8ff744fd8df1d1b9e86e806ff81c242c5012c22322049c17a18594d2e8c5cfa193cb52113b02c2a0201e8de646f3a301c0c0a0b97037401ba80df40711071f81ce9ba5432790c4406260314032f80f3407e003fc81730173e07a947ff227ec6f32b79e43068de800aa0de0a1b9ea7a01bad0f675bc3213840dd40de76f2b379407b3a1384606637844ec108ef4227053e50c1a08ae045781c291ef494ed037501380090c8de71bc21166838001c45bb7c10d00938848a0800b77d13b022178084220be1bcc8de7437a21bd90dd006ea06eb837781c1c070a073381ce02c508bfe2c95040042582211cb53c32796ebe85d4031101898189c062803cd01f800ff20ffe5879a10d1844c1001193cb741455f0c50d198e84a2025203ce91cfcb5214374010d00e20049c027f0275913ae8461031485ac423b4100111de88ae022a81219105e844d02b2a1509b8141001193cb72b18a1a331d094409460252017381cfcb5214374038180e200e3e039c81325186e09d644ebadb41160c18da11de8c9e45d30301c0c080b9717ac830f917f4371549772373d1bac86e806eb81c400e300e3e039c837dc6da0b706264908ef53b0237991bce86e8037501be80e220719071f81ce8115c0486422681595089a056642d602a1d0c6c48ce080088ef57f68d07914ce0a6e0537814e00a720755075703b9c0eea078d03e281f681f7407e103f101e890f5c85011b67a33bc19f6100f47e3a39f91cfe8742437401ba81bbc0e3e0723037e8093804fe0992211340ac8856542d2816b00c3407d6456f24a01660430dc08b0159669508a26029482958115e0f6f44df8db19b62c45989924293db6241271b4e419e8148c052508ab23f1d23f80dbe4371217f019fc06850348034b808ec9279023081f5918cc36a81a0fa39f90e8086e806eb81c400e2a073c070f364d839aa1cd91cdc8e6f437401ba81bae06ed038701c441cf60e2f6c9b35cf42910d9306d2e85fc6c1d064e464f213f809f80fc747bf228d80a34355142d282ddd1b2c8d97467f01a001b7c06e606e38d98c0cb4b67d0663ad07d182e073548642ed68477a2dbc1cfc8e7f43a121ba00dd40dde039401cd40e780e4f06fd01881090c86100487016b00ce48c6e0228015b80c98aee142cea11a4593423bd193c86640663a39f90e80874243740375c1bbc0710038a81cd40e780e1e06fd01885090c8c0e048f019a50c5227ef624508ef464f22dbc16bc05b81b07a199009fc04fc07e3a3df90bf80a36028d0d545198e8e7e473fa1d090dd006ea06ef038180e500735039e0393c1bf40621424323038121c05ac03eb2d8881f5e859d1a7b219350d288629067f2ec383208c489164c86290234813d40cd284c946e3a1b95094a0680068381a440d1406a80473a269d118e11266c1a04fe1f8f08ef42fe0d39119fc0d0f069b81a981b0e04fc07bf228d80a3435515af5a39f90e8486e806ef01cd41bf40621424323038121c05ac177181f591f5e86411af3a14f014f40449025409a7864f2331d683e85ad686d08ef473f239fd0e8486e80375037781c0c0735039e0393c1bf40621589122c99090c8c0e0314813d4121c05824264a231c094a79da11dc864e5a8aa285c142c354807d7ad67d16bc05b80d0384b8919fc06900353036381b2c0476423aa462c08d211b14240277c40ce025ad034aa1a591a5c8680034101a140d5406c9034081b8809b8b4c7042b83f1d081885fc046381f5918cc0b360326a49b42c8cd57d0bf80fc75ab9032796afab5950663a28d863263dfa182e358f42d282d5c16ee92800fad0ac7471fa1c810dd406ed039b01d14187eb18a0336218400fac862918c4a192565a40db7467f16d68477246c567d604804d08219210d288c6f067f0c6241b1c2d5a11de8e7e43a12d4850dd00dde04c701c401c7c073906fd04c9111de844d02b2215950b58091e095d84ee9aada1858244c918c0c4108ae0477a32796aa285a505bba4a000fac8b5702d6125b8477ad340193cb41f4663a1cd9182e06ea071f8ac797718c5246a5a9b49434821a450d248cfe034001a080d2806a9036401b381b7c0d4e06c781ad00d9829485a638cc2916ee86e807e3a1be81cfca56a11dc9a01024022ddd0d288696467f01a080d200d8e034086f245ab439f9686886e806f311668477a1cd50e7086e806ef01be80dec1166090d08ee4327247f00a50b07006b32359d0d6886b5467f01a000d040685034a01aa40d9006ce06df035381b1e069203668d31c1f8e85fc1a76ad3c80cb4b4f605bba16a91ce423b911de85b11a71048083272327c0b60d3a2116c94281c7f064e47d7ad385193e34e405bba23b908ec92793dfb08ef497122439a1f423b90c9c865a5a6d82ddd3bd616d211dc88ef42d282d380b5407d6424022cd80924107b1a0fa39f90e8486e806ef038f81bf433db0ac908ee424b05b4847722ded0c9c864943242d2dc0cb48666031502ddd0b94863a02f4817980b68849609b90b7b43272327c18de0cde0a93a2ddd175e0bb6062b9e608477219390cb48666162f0b77845783dbd137e344142fe03f1d0cf4049c027f0d1706660343d07d7ad22d1b6e86dc46dd21b7968f48cfe034001a080d0a067e034a0363c0d980d27093cb30a8477a19250c9086291a3621ba81bec0711071f853c060a694df0226845990ac8898e048f04ee8327236dd1b74b070582da33f80d040a2e028b01b201b7c06cc02da0c7cc32d431b8193c871607470299929e086fa437403a1868ba0cc743320c62865a431890fad0616251b08ef464f21428143e0a1e1a2a8a5b4663c19b40c2c344507d7a48991c8c8e47437501bb41bec0e8f165fa31b8190e064859510f7e98a48c5180c92b4380c9134274477a287852dad0de629231460324a19210c70063a6565341f439aa1ba1486ca5b4477c2dbc0d8406c5176fa11b4151e058d458fa15e518dc0af702ce864c99980d07d0e6a8e6f437401bb40df40e2f66551ba6193d04004477a1115a07c6ec825dc34134374037980e6a1bb8491c1169837d039f83770965522d3328d03d303cfc0f52076a076b01ea00e9a07a403d083ced0f0832a119f52140813fc07aa479f222bc0cf4049c03cf226fc144e2f0f023aa235867d606484324a31d80c72154558c4846c40c546c2e60e823ba093833e54677819e867c41eaa676807aa467d8928c5d4214f013b02cee46774852967b5044d090d0c9e553a0abc117de05d6439621cb91cbc86e806eb81bb40de20710071f01d001c3e33c6465b0305c583a94ae080088ef464f2331d146c051d04e78121910bc087f4210811984eb499a4477c38bd4a3e86ed05f3839bcdd44191867068a570297014c819ee100f4a6f839f90e80874253b021ba01bae0dde06f7037ec0e200e3e039a81cb81bf4339c430d2c1d82002ce384b7205d6461f22eb8177c05de05dd8551509dc945b421002bdcb60423bd0bca318907a32b248670c88ae046704868477a22b8247e121a11dcb323079f2c5185e1e0f47423b211d508c208d602360cdc1143e32eb0324236dd19fc067e034a1b4a84772327966988a2602948295866ba0cc74336814702362079e44df814a123f80d664206233f808c4481608008e7e43a021ba01bae0de606ff81c400e6a0e1e13b026ea1139e04ec44eb22eec084212c211deb33a450f0a5b4193c8cc7430b0a9d50df48df646fba1ba00dd40dd7039a83a380e5c11a4187f0c9e59980331d0c2c3329130c218285db80c3f4d9e0a66873f21d090dd00dde038a837e829e0299a0b6a06421775845f129e0182c0e8d09de1983a36dd0db88dba436f233f80d0006820342819f80d2806c806c781ad00d980d27023b211d524f227581985014a1137e08af0f3d0a17050b02d58b78c100111de8c9e43242192518dc06291970214a414ac0a36028d0cbac198e8e7e43a121ba01bbc06f106f301c401bf4276042432217810fe8421023304ee83320305c65a431890aa2a3d19175c159f530c23a1d0c2860c2658432c443320305c143e32d218c483d192b3eac1b0743a53c00dd4071614cd0b7b4327216f818de065a4d6ea36f90dc086e2467f01a080d0a069003409281864f2cae8663c23bd1cfc87424374037780e2a0dfa0a782669833681858656485e5031d098611e8e860a2a410b7b4327255150bb4062a032d236f91b7e8cfe034001a400d740db6023aa1559162e31ea144ec1c213ec04fc0b5b23cf919f624a317508a9d029e0251f1715abaed17de25b9430c8175918fc0a360396aba8c5334100111deb14c445b81178117c08bf023001d200ed0077103ba01de81df4078103c1010380902076c5933a27d809fc0f07467d817f037508735439b239b90dd006ea06eb839380e580e7e038881ca41cf6c62262ee0501024e0c89914ae052e067d833e8201e8f07473f239fd0e808741437401ba81bae06ed070301c400e6a0739038681cb80e102fee0276227590c5204a50256817592d0e063642f2858b562940af7060701db9137e06494aa2a36dd0db88dba436f233f80d0006820342819f80d2806c8034681b440d6806cc06938177108ea8476420e89d602356119611dc864e58e8217f00bea05f917f723c1d0e58872d439721ba00dd40dd7038801c601c7c0728072b03a181c4e0e4f074701d0063c2866d030b0c7c863c88c6e0324236dd1b7486de58a4833f80d0406850777a1a500d900dbe03660349c190e065a423aa3b7911ac05b40240216a85bbc28980a520a36028e013b11dbc876e43148bc3c137e0649423aac1c111ac46c609f00cee58c88ede864f2331d4a56a5b905b78c628143e0b3e0543813b12d5c8629056b015a80c92859118a48eef864f26ea125d80735439b239b90dd006ea06eb838981c9c072c073f01d180e220e3f072b83a1c0e520e7b18c403c1d635205d643050c6cc198e84ad063384ed864f232d816de04ad04cb213b50c6a05e202d701160567432790bca061418c483bb963140cc743368c6710c840c860777ac51876f4c6641dbc8a3609f131924294813b10c52318f48d8abc3c92fc33b90b6a31461ddf0a26028e01db9137e30700c930c17569117462e510c9e4dd1ac600198eb17e02eb212b40c6413b6143e063009d90b6f063d8c48918cc059d454f016d4593433bc0cf40521052302938149e11564783a47f01b7c86e24503017f019fc06850dd421a401a5c0735439b239b90dd006ea06eb81cb01cfc0711073d8327908ea9279077727ce418cc0eef42762c48909da846e050f812b41dbc9251198f30a1589eb143825c925e836f2c5110d0a349e08dc2f0f08eb1b4935ef2fc717ac8bfb826088e7e4a152faf864f218880c4c0c4e031403b180f00079a03e881f801fce07f907b3abd64624031291892a27d8624404fe1ffd0cef033d03ff9140cc4860a02311907ff233ec0bf8325a0e788e7b43740375c1b9e06fa037a2f449875228980a520a56052b8c3cd25dc8dcf4374a1ba00dd4049c03880389c13ae96a744c70261c08c20620423b230bc0d208692578783de919fc068207c3a26fc0d6804f94294211a4142e0a16097101141770cc2a04ec08de7437501c458764196918de172a0800b0e513af30b7586e0c3906150040042561a7089772373d0dd286e80375012700e200e2760ff08ef4285014b8143c04ac185ca4bb9131c09870374a37590c4086ea06eb812700c200c2f0713837dc1ef489ef0243226fc1f0e849205138bc3c60e00528423aa19211acc846c0278033f976fc1001615069c26160852d182fa4bb91bac8dd706fbaa7598210c0f4132c8c371854829995ffe9d82606c53c21b9e8dd643740375c1bcc0df70a782760864f2bef10c4406260627018a01d8c078003cd01f440fc00fe703fc832dc5eb2306a46778295c0a5c05300299033ec1ffcb07e49772373d0dd286e803750127009fc071007138275d130ec00e4ec08de646f3a1ba00dd406fa038881c641c7e306c13af0db75838233f8142c48161b74b05b4341024dc8c74c14d089abfde187e862142fe03ff90cf4302302808c10d0a5a0529182909d811bcc86e8037d2a758477236dd1b748cfe034101a500d68109220ef132411df12ee42628373d0dd286e803750127009fc07100713827bc1f0eaf0f023b21184276cc10125dcb0351b9f303e5819916698183034870321c110dd00dd706e781be80de86f160df486e84aef249b46f3a1ba80e22275e112e08ef45b7815b0115c0486437d21ba01c7c0e5602b2a15990a8416ba080088ef4263026380ad8045504570c0485ffc0486437d237dd0dd00dd7071f037585fe020be080088ef42968c020090c86fa43740379849368846116d08ef42268459909201d5f1bcf09ef07c3abc3c2d185a9e24861bd6089a116646f3a1ba80e220719071f812b011de96a7448f023383bb6490a0c882f9a108c04250acb05f55e9d04004477a11140800afc8420b01e08081c0ed64306811385fb686e807070bea50e6c86ea03852783838c038f80e6a08af17e6830fd0c428bd702b6017e40aca962a52bda2d5c543c403d5e7c8741426721bb4384418357e041cb10e5c8e5f43740375c1bbc0de65f632fbd03d481e8973bc11397d34bd645f5286e806f30bebc201e2f5143972397d1bae0dde06fb81bb97a941d010e848dd706ef037581bf4bd4a0e580e7e0807af5182002be4114dc07e20b49a59491c7c8e3f4390a1ba00dd40dde037d039f81bce07360386053c0264288b6428882638a7ccbd645ee6852e0298014c8115e14ed17c2a1ba05ec204555eff0dcf070704bb8099c1bb84a1489ae97bc2373d1bac86e806eb81c241c1e58ca080092ee0417a25582b3c265a08008c3f4310a30bc5eb6045517b0a1ba01b9e06fa070704bb8105e84ce0ddc225581bce918109ad0de60384822d9131c12ee4ade84d68296853b4a7841cd50e7086e806ef0373c0df406f609771bc5861fa188517ae05f90bad072c43972397d0dd00dd706ef037981bee06ee09771bb8825f0bc09137c04e102702f3d829715f4979c022bc1eec07b603dcaf368457878884578f7692530bccd115e1dba5e4685320a7821be90dd00e3e178823ffc5e508ffa4a808f7a9792211380c1a16525d270fff5e430fff178f022bc7bbc1094eedca21064f4bc6d115e3dea5e2c10020800af104227018345e262bf94537014e1484c295c0a5c05305ce308af1ead064e43482349d19fc068506df01b780c928648431c831d80cb4862a2a8b049c5ddb0b7b425001e280f22124d4932909285bda42490d288696467f01a080d400d9f0d5e813090b9489671ead29090f5d05e90b9509fa5d25063013af0c9e46fb237e90dd40dde074701d0819dc331e11dcaebd0c9d2ec611dd063209dd0d1603548229826e41c551c5e86e80376839f81cde4c8611de8529028d01219089a0565471f238fd0e4086e8037501bb41cfc073603a2895f8990c1a500d32092f090108ee4327236581b8c0b774334816c00b62430611dea51f174e823bd193c9ba84d9b01cd50e6c8e6e437401ba81bae072c0743839ec0bac8632064b231f8198e8a1f12bf0596053341ba81d1cb2fe0df4a46d437402f9cdd4c2fbc0baca57b43962287c0dd00a664743014684afc121a089cb9ae16f68fff16bfa299c0a68053502e481d500eac0ee603ba01e380f8807c603ec01f641f6e07dc03ef23efc0fc0080e02e002e1c09cc2de81732211385cd68a570297014c00a64100f4a6f839f9116c86e8022a94a395fca14b429e086fa4a76a1ba0185eb95e0f5aae341715237e91bbc074208078b9581f8c86fa5236a1ba00c280735187f064e433d068d00aac86ba46bb235dd0d788d7a467f01a000d040d07034281a780d900daf035a01b301a4c0dbb06a3819250c9084c243172327c142e0666029422ddd447205b4458b047586f321ba01cfc100f125183f190cf41a34160107d582812af082ab21ae91aee86bc46bd233f80d040d07034281a500d520dbe035a01b301a4c0dbb06a384558130c84a51704a14b80a600cfb0807a3f191cfc86494374018a40e200476423084ee8477223bd0c9c8450045781154115c0f6e42432243822cc8480428b014a1142e099f032d24b88136e866d05bba18400cdc05a5061fa19200e6c8fc643750539154e80e3f12bd252b83068305c0c1407ad4b4381140115e08ae07b72b6d50c9c8c9e437d237d91bee8dfa437401ba81bae0dde06f301cd41d1c072e03a101759201e0cc74dd4219b417ce055656d8a3f190d748d77435e228580cf40cfe03410341c1b7c06b40366036ec0cb485284324a1998144c6b1e11de848644870b64411dc864e42ab21ae91aee86bc46bd233f80d040d07034281a500d520dbe035a036ec1a8e048048ab026190a2c0528450b8267c0cb489b74336819b84b72864807e3233ed53a423b91bcc86e8073f0403c49460fc642ab219e8346806ba46bba33f80d0406940366012010a2c6abe16f6864e47ff8af250b8a0b8e05ff818000c020c06032c019641d760ebe077b83be80f2c07cd07dd03f7c1fde87f905bf017080ca2065402730b4e10a640a56052f853c10df48df646fba1ba00dd40dd706ef81cd41c4e0dd6039706ea10800845004578115408b4045903dd220bd08302c4a467f01a400d400476423aa261909848461023481294096204b2021321f050bbc04fa42f605d68477ab47919de0a570297014c0201e94df073f21d010e8486e806eb837781bf60dd606fd06f1508a008af022a822b808b007ba424322439637cafe40f62aced52518b414592404004477a22d908aa08ae0a72210800844050216098a9d04aeca46d12cf012194af685d64ed2249203964100111de860a1649022d908aa08ae0a722108008420502153a017594b72a46d128f81cb11cbc8486437401bb4143c0710070f95b98200232791fec867a16232305c0c1426184b438b2e91bcc8de7437b21ba00dd40dde06e781be80e440e7e03a301bf80e700cc74dd4217b00bda2cbf124a8100134e084180477a1140115e08ae03dd2121958948466067f012451b2c05a5124ea2d785bbc23bd0a520a1e067722db82434100111deac92164821140115e04550457014b00a520a1e03dd212190df48df646fba37e90dd006ea06eb837780e6a06f9071383a381bac072e03a106ea1105e91a402f6017b808300471027d0b1290f828cfe0259131d844b8116124dc100111dc88ef445b21140115e0455045701ee958e6048646fba375c1bac082f420c0b12919fc069006cb036b81b6e234e1456a11d50c92a34b03172b1805bbc243858ba86e806fd8100111dc94e4420c0108058948491467f016940d200d9612fdaa2b516ee84754b8906f40092816d2080088ee46e7820bd08302c4a467f01a401b2c234e098ea97ed515a847551a5812c837a00b77424a16bc833f01aa408188966136d04004477a5fc915ee2c0216040b04c58362c3043740373c378aac26022a822b8105e84864210010880b58124253260491871f01cd41d0c0c3f4acf84c850e808dd706eb0b074de2c2238112e09a6426925391142c04a60427047c52fdc115408b0593e0df48dfa4374037780e6a0e8603a10567c990c23bd143e0a1e0457012190df48dfa4374037780e6a074226430d4e46a7a1a000d0406dc036c1ad786f32379d0dec86e80375037781cfc0e87039c2b4983068113857b408af04570af9437508c3f430a015b04c3085de05df015951c7c87214374037781c1c070c28ef08ef439aa1cd90dd006ea037d038380e1404864267014404d74100111dea4a31537022d9115e0455045705391084214f9426b21440099c8486438421bb437e423b90c9c8fff15c92281c0a080505028301d441d4c0edf03b881e281e2e07c503e501f301f3c87d003e8823d811f40ca6032a872f909cc1cb907d3a33ec49460be7122f02fbc48da05d64de2a1cb10dd00e3e15ce03d5d0c1a044e0aa721154b27c3ffc357a868203448353c0da82b0d026822699129c303e11dc8fff159221028116e045c047d81d241d9e0770077381de40ef8077e477f81e0009cc2b694299014b429e086fa46fba1ba01bae0476438481cd40e5c0690469326ea119fc0d0706df0351822ac09864252853e449485baa56aa8cef052b814b80a600cfb0807a537c1e0c874043a12375c1bbc16ea4d36037581bf4060d03bb29964de2cad041e0c867a0d360ad3c3bb468dd06c4ad1c4c3085410b752ad150ad8a42626428a1f2b3f06140b75218340a1c0c3f422a96a49251811d90d208d26467f0341c0d9c0d4604c321309094a0502153a02ded48da251f157822fbc0bac872c437401c2454ea14f9076ba25380b9489670457876d87ff8a8dd19de0678033d01484148c2acc459f83ad80eb8077a03c883c981f2c07da07ef01fc51fcc0fe703fb213984946ac2e08009ef608930502153a091b44a3e14f0157822fbc0bac872c437401c2454ea0a66557b8a9cc1ebe9abd4341035580dacabb20c1a25b947afa6af50d040d56036b2add8dd42aa4d0e6a860a251d08ef464f22fbc0bac872c439721ba01bae0e8603a00a9d414ccaadd0663a95f899242ded1ffe051c051b01ee11efe9ac9425901a8119fc045006ab81ab8204a89ce0308a1798279423bd16f6864e47ff86e5454cc86220623818940ec40ec703c083cd80fa407e103fa01fe816fe07fc43ff2139849460502153a091b44a3e14f01553a96e54cd2851c051b01ef11f0c84b2027926e4898ec23bd55268bef02eb295ed2ab0872c450f830bc0dd00a6643de23a182b3e257e07e7a12192fd0051a091604c282002327937509b36039aa1cd91cdc86e803750375c0e1c072c06f781c440e320e3f0743839ec0bac8632064b2a9d414cca59e13f7a19d013aea5860423859b0234499a0477c9a7c200414384fd81bf845f389e882eb41c250e1486e8037501cb00e6c237a430a0c3f847723ffc22ac91e908fe036f91b7e86e04370a33f80d000682068381a401a6e06ba03550367c130c84c242588a8f508800442044301d201d2c075203aa83adc0ebc0760476301d9509cc24a3023aa9afc4d12860d132f8e9e85bda6af4547005ca522884a98c3e8b7b8200223bd1ffe29a14417024f80944094604a3812901d2c074c03b481e301e4c0f27079701e611e6c0f37040f010440b9c04e614d1233ec54100f0e43068113809ac8709438521c310dd006ea06ef01be81cfc0736039084c85187e88ae02b6012190b5a159a357a8682034b034d80d6806cc03700a42915ee08ee4477a19390a0429c5437401bc41bcc071014ed02ddd16bc29b7024022438142c05284513019c40cb486640992232791bec8dfa4375037780e1a0e8e03a10331d0c2c1ab0067721e2118fc24e90f1308ee4477a1939193c8b4f05a7012010cb4849213ae819b40a50850a04eba18c0198e874246ef037e8090c887f22cd08ee437d039f853760b7745a78a6cd0900850a13ae852884772a6dc0900890e521b064e53ae82d9c300414a211dc88ef432723279169e0b4e14ad212010cb48a874249019b40e3484864663a375c0e8895fa42443cea08008fff1480229b814de053803aa83ab80eea078d07c701f681f6c0fbb07df21f840fc4081f02e68139852168cfb02810a4240f5c9abd434101a580d300d3603528353c0d6806ca036601b800dc8290a457b8a5a90a5a14f0424f01be90dd00dee071f0395808d01a6f4b4c011642b241d091bbc0dfa26490c9e54990a5210dd006fa0391039f852b40b7745af02b79115e061607b7a331d0cc8a3aa11dc88ef4327232790b4a0b4f05a7012010cb48492033681219198e844d060b895f9159c92400e8b08ee4477a1939193c8715071f02999144c0528450b828580cb4848043368124816ce0b7742d281591158e844d060b925b84772193916de050a050f0287c0a50a75d024022d3c16ee8671032d216d151c8290d4374038f81cac16cd42d7030380ac8917a444702699122e84cc42bf06b250d408d47467f01a140cfc0d7a10aa040c8477a1be8992484887e3ca3b45bdc1834089c0565471f21c850dd00dde070701c313c242ded1ffe274e03fe03fe80ec00761077f03cbc1f3e07f103f901fe051ce84e204e303ddd0f64a8eb1468216f940f45fa0d64c19390cb48b6748cf28ab42f28a371468423b916ee85b102d80120123620464044789178aa2a14f02fd0098651e98253c0818a3c4033f2860c19fc06ba0aad154554628261947a6094f020628f100cfc8cfe035d086cd0cfc23b90d4086a143512351919fc068003410341c0cfc0694036401a340d6806cc0693011d908eaa75802942122008caa3ae45490c1e2b3f0690035025bf87ff8a1d50a5c0530144283f3908008fff144781ec9089c289202eb21cb10e5c8e5f43740375c1bbc0de60384837dc1c1e06ee14221bb885d7018d40c1c9eea193c8fff140f22eb84c3205d647fda1cb90cf80cf6241127905105067c067b0cc7864f23ffc0f64995407fda19f019ec0cc743a02375c0e5c279c430705d68200223bd1ffe2803540e8a1594f2007b24307011380bac872c43972397d0dd00dd706ef037980e120df7070781bb8377088af022a822b8099c14e44243210840a2013521ffe0fce420023ffc508007b24307011380a1c05d6439621cb90dd00dd706f301c241c1e08b6445781154099c14a429c90fff04cf0a0e90a040ffb530ca0f7864f23ffc503c8bae130c825380baca7dc07fda26190e588e5e4633035190dd006ed068381c400e2a0734039e0387c1a4c0c1f464b211d919ae04614fdf27b64fd50fff02968297c29e086fa46fba1ba01bae0710039701759175c05e105df818380f6484ee4230811d90d208d26467f0341c0cfc06ce06a31a8787ff89f681ff6a7f2107ba2eb84224261902eb226190f64872c4252811380a1c06e8038489af8cb3260842ffc65e614cc84ec44f389cf8227014393b542ded0b9486ce46cf233f80d0006a0035b01ae81a7c04c24d6486ae0413812e20bac947f0bfd0fff13ce03f390a040c6613dd22eb80bac872c53d101ba00f648e66039e025380bfc064d464b22619166c0c6e0350235191fae8cfe068381b081a4c0579023b27d8908c47bf21ffe154553d481ec94f5c8cfe033f01b38350e97ac420089d7915241a401a6e06a0035b01ae8a15c11380a1c27a202eb2257c4ed29466135f072c439721ba01bae07090707a78487ff814084f0405d6439621cb90dd00dd703848383c4f0807b24d5ea1a080d2c278544a7026190d408d46467f0341c0cfc5f8a303a5516089c050e2d2b040047ff82eb80c6415454c0e81ec9089c095f0287026bd0e12870a470b21ba00dd40dd706e781be81bce07120de2a13b9084069c212be26be09dc8461023b21a411a4c8cfe0683819f848a25eb2116c8897493705b8471508ee449381254125c215a16ef08ee43272249c09008489023102ddd08188671023685b484772973508100440022081108110c08fe03a401d481d6e075e03b103b1808040405023d013984c968cfb125181001193ca7044607018340c140c17074f25a1c4e2e8be70dd42437c0e6a87364737a1ba00dd406ed037d01c040e1c0731073f01d180e220e3f071786f15198ea48d063d820bd153e49560c9ca5b9433689c304cbe86a04350a33f80d000dbe06a72705832721b391b3e8cfe034101a980dc01802134d0c9e47ff89a8d19fc0690069b81a800d4c0d5f06b3036581b4c0476423aa1309130c8461025889afc48da251f0a7809b391b3c8680035509b581d3c894e12fda14084cce05284d97a289813be0c0f43a821990169c257b45bba2fbc16bc1b3612db0cc78477a22b8090c851002810999c14cc8a260a510b7b432729a254cbe06aa46ab212a50d00068202df02eb81b7e0d3f12bda1991013c10010c280be703102437c0e6a87364737a1ba00dd406ed037d01c040e1c0731073f01d180e220e3f071786f15491a082f454f85afc20a4075042370759820021aa40d9c2689430a02f9c0c4090df039aa1cd91cde86e8037501bb40df40701038701cc41cfc07460388838fc1c5e1bc5524682178417c23bd16f6a46d122f0947c29e01bc55339813094cbe0e9e4227022bc08aa08ae074fa121912ce051002e5251ad175c4a3a11de8d4646838349808ec846102810999c23d28a2605332287899241428147c257652cf055610c200c2f04db8e9f85bda1309130c894e02e52259d30ac100111de844e022a822b8105e848642a1010800b5805100b15a2b39248037fa16f687654d3603abd4c56852e067b8403d1cfc86e80384898d04bf68cfe0367098e40b94943626ad2112130c826191d3c84a528f50b7b4306896e51d3c85e5130c817290d9c8cfe4bf70b7b530b230380c1a060a074f298610bca261902e521b3919fc06a606d7036dc134c8649450b862e90891b1c82eb25204dd5c9850115e3a7e09b0260d12fca27f80ea0a5fb4db5902385bda17940c280c3f439b21ba80e1425fb467f01b380b94a11204c321294129c0e9e4227014384d7c1a300d20494a16f6864e52f2095ed175c1a37106c01309130c896702e521b3919fc0d3706d7036dc0952864943172327c142e6c6e11de8a1f0acfa18d01d0c8e8743a221ba00dd40dd7037d01c380e580716039b01c4829e005d64dd422999177c169c499196708477219394b7a85a002d081e4416ee8d964366233f80d04067e034901a8809849c19130d22fb4323033ec09cc959a193c860a060b9247830b031f82e1695b619dd0c9e439aa55910dd006302ce308ee43672367d19fc068206cb01a583a462dde11de8c9e450f0287c090c8cc745b711c0864f22dbc17de060a0dd426cd80e6a8736473721ba00dd40dd7038703a1c0e520e7b04e7a18c837468c96463f01904198e959f0b3b08ef52b6218c808cc08ce024702478497c275e182e063002d6866c8b439558820022a18107e2b3a0e20275e4ad81ba851bd230fd17de072c4b43a1ba00c60071009d90735439b21ba00dd4072c0388a4bd8200223bd494c249e422f022f8117e0906048381da01df6078103c101038082004811251893604a1c251f0281094ec116c844e045781db94a780a664285093a41dbca53f437501cb446f48735437401c041c4c94f60e040e2704bd09ee8294a5369293a14a44a6e25300bad25240e59253002eb21cb10dd00dff038824b585f786ea10e6c86ea038896c1864f217592ab092410e5d0a664285022bd29141ba00de221fe0edca51912748ede838aa38bd0dd006ed0396039bd1bd494450dd4072d11bd21cd50dd007010713250f83810389c290427ba172c0be7030a06ea10e6a87364737239bd0dd006ea06eb81bb41c1c0e26073f01d180e00070a038881ca41c5e0502127321160115e076e4267093c014cc850a49d9052904eb212c10c1a26ba49d20ede432004f88513812c823d2130a116ca4e3422704b0864f22dbc13ac9ba34276a14a4143e064a06330331d251a167616de0a5602968297c49781ba8439aa1cd90dd006ea039601c000e220719071f8395c497a8b9604eb213b1096086300633011380c1a05ae0eed8ace8b6085d685f382fbc0bac872d437501c081c4e92d20960275a08a008af03b7225e813dc0ede4513812c8098486a0467f019f80d2814f423ad0400422288ef85f3a37a837b291cd1bbc0be7039c1ba8919e244a830c8158856f4100111de9166022a822b883ac22d908aa0897105f102f431021cb1208206e806f31bc58200223bd193c840d044b81084084404200457822b8090c9da40663a31ec48ee0cee42b682b5c17cc8564425e21400909414a40a540a3604e789d686f321bd90dd00dde039601ce11bd41be91bee86e806eb81cd40e5c8dea11dc864e4d5ea6ca00d04065a434b01ad0145c67ea0ddc90df46ef02fbc869c373d0ddc86e806ef01cd41cbe05d645f781828310c2ded1a8c06bc0261226190bd4041e0aad0b7b432723ffc47a42415420088a9009848986420e0253c083c04a6041b811d90d20869143492349919fc068003410341c1a2c069e035201aa40d5c06b8036a834bc0d9806bc04cb82ddd0aac9e1d02f5055150a928c47031201894194e1f6243088245d147c09b70de304b8847721a401b2c8a6a11dc8b7b432728fd00818867e467fa1a0519fc0680034101a400d400d66035b01ae81b2c06c9034b011d908ea898645bba1250090088c60244014a10ce205b442c501559176e14fa16f6a34e467f019f80d2806c8036708f9c0984a3d3025b02598469e172a11dc864e4350a1a891a8c868003410341c0d1a06cc069302ddd08ec8475493c8125010ae046d0232a84d42da48f1c5bdc2ded0b70239b42df08eb84788a34e467f019f80d282356026122619176e717611dc8b7b4206219f919fe8681467f01a000d040690035001ae80d720696023b211d5130c848905db812010aac88d70a9308ee42008253c14f60986435021a851a8ca382467f01a001a0e0694035c01a181a4c054950fc054a023ac100146d48401020c08e290c4407d203fa01fe847168be705f7817591cbe8dde03771a708eee040085bda551546f085ea11c102619083c041c39250d4646a3a341c0d0a0d2606bd011d9083a155a37508bef0bad08ee426124c7c29ca06a046a3233f81a0e14a0433f0349808ea89270a7a14d9913e08d7c16f685ca5148a8975096c0cfe0261253940cfc8d5a16f68b8611a5a8d3919fc067e034a08d5846a0130a0d428d4643400341c0d1a0d2644e50966045787bc834801a8024c011d60818867e467fa1a0519fc0680034101a400d6c06ba035c81a5808eca30008eb04923d6d08ee45bda19391ffe093f0250012840f3205c102e2049350d4086a143512351919fc068003410341c0d2806a9036a81b681b7c0d4e06d3836bc1b8e06b403660349808ec84755187216e009120480446b8249c124c08d6031e06e5509b20668030916d18477219391ffe0b77424a01201118c04880487818b40a5084d003388182096f423b909120480446b8152514342ded0c9ca2d6425001e64100e040602e081710249a879c435021a850d448d4646a3a69b019fc068003410341c0d0a06b806df035b80d980dbb06bd014f80c92864842ab215250c700589032d219985bbc82a8424407d403b303c1c1fdc0ff707ff0139844222296115fa10042a8a84b602a405394098486a0467f04d8c0cfc12792f5908ee45bda5515454e040c433f21a0519fc0682034801a800d6c06ba06cb01a5808ec8475426122ddd092805ea024021559118c14fa454809864252a285847721a810d448d46467f01a081a0e069403660349816ee8476423aa118887748931094a227d0aa2a8a1416f6840c433f233f80d2006a0035b01ae808ec84c242f5076942ab41001083004a603da2143829f28709422a92368200a26f83672367d0da08cfe034101a140d180690034b01a1011dc8476493c956685bda897519fc067e034a01b380b9484b6026121a851a8c8d4743400341c0d0a0d6e0693035e8a7342ded0d4006b6035d01309096c08570215082710b948d9e46cfa1a000d04069a034b01b810ad42ded4470840104c321a810d428d4646a3a33f80d000d070342819f80d2806ce06b7034981af414e60b950514339d08ee45bda1939130c86a04350a1a891a8c8d47467f01a000d040d070342819f80d2806ce06df01a181b1e06b40693035e8081885ca510ca19a00b54052842402249c23ac885d083a11da16f6855650fc017a0179c18b216ad0b7b42df087d4130c86a04350a35191a8e8cfe03400341c0d0a067e034a01a181b1e0d2606bd085b8438c840c50ee829ec43f0127916ad08ee42448122841f41001094a094e03da211380c1a050e0a7ca1c250e14870c437401ba81bbc0dcf037d039f81bce0736039086ee1201e085e0b278c3f83320873d094a094e03da218340a1c14f94384a1c290dd006ea073f01cd8990c26190d4086a1467f01a000cfc06d10206229ed0a84867d43668cfe033f01ae00818894f053d826190aac86a246a3215250d040d0703660349816ee858a08eb0b7b4350036581b8c098645bba2ed8176e094e04a7817640aac840c48bd019a519fe90094340016c40d72152616f6864e50c6233f80d400d9604c322ddd176e094f02ab2103119fe8681434001a080d7206e0081d05498327219f81b7c040c432d2253c14f6098650ba855685bda2ed8129e040c433f233fd19fc068006c3836580d720afe45bba2c3c2a4c1a810d448cfe034101ae00d9816bd0a93212b026121a810d4286a246a3233f80d0006820683819f81a1c069406df0363c1b8e06b403660349824f2854e11dc864e42dc02d3c169c121809010a8f0aad214d02ab210b023ac19390ccc0ccf0bb908ee45bda19390aa205da02ec084f1427e866802d5014a1090084950493842e847722d59091211da11dc864e45bba84d00900917a032d219c4a61c23b9092c0494085d08ee43272196916ac8cdf048b052885bda10b410ae055645db826191a8c8d070693047585bda69b041eea0fa10890261909848bb604a7819251b6e8dbb467f0341c0cfc06bc30f708ee432721a810d4286a246a3233f80d0006820683836f81b1e06b40366036ec0c92864843150196919bc0cdf05bba14a1122c2d5a16f68bb702ed181f85bda68dc41b004c25070083b5096c209c42e524fdc35b42ded4186040c433f21a1119fc0685035b036dc0da0053e032425eb42e542ded0d7486bc467f0341c0d9c0dbb0b9985ca8477219390d4086a246a3260a519fc06820683861350d9006b406dd8327c0c929aeb0667019980a508b77449705b485bda82ec130c8d464c14a341c0bd20dbb0c910b7b420f015590bd405ca43672367919fc068006d7036dc0d7206494324215250c5c858935f70b7b45bf82e180ffc98290ab62261909848db7436f233f80d0a067e06939c198200810b49b542ded0c9ca02e4677833ec0a5c05311044a2e3c0b900c46032b03bfc16fe0b8603ff227ecfbbc2ded0c9ca06c42e302e3817fe0658077b81f341fbe07f905bf03fd9201e89fb073f21ba00e12150e0dfb8555d130c84c24693212941a0e14f9035e07738b7842ded409016b61031a14d00a6a0ee603ec0545c2aa4817d0ef007910f0d9cde85bda81691d9c080702e09fa6847722ded3cf08806023c83c1934d820071009a1ae90d788d7a467f0341c0d0a06ce06dd8351cbbb4810913f607f607e303c180f38756e16f6a03b429a014d40fb00fc649648554901c21de00f2278164064203447670201cfd34756d40443c1a16f685c1095e03c18eadc23b93fb4840a040b011701dee0eff3fd3192f0cb5182e42d3014e8206e365e16f6864e4d1b82de90b7885a8097e017290d9c8d9f467f01a081b6e06e0085b864885bda2abd155c853e435b235b919fc0680036701a840b9485ea09850b7b4ffd21a080d980b7a4ffb819251b768d0706a301af0df741a800d7478fa16f686a206bb9bee85bda19390bb406660557a2d591aec86801b1f0d97436621a000d040d6e06bb9f9385bda27e808ec86904693233f81a0e06ce06a301af0130c84c24557a2ab9176e78ea16f69fb7429a014d40f8c07d803ec83edc0fb80fbf03f0015510d748d77435e233f80d040d07034a036f80d980dbb08ab02de90b7890bc08510797c1f8c857503eaa3eb909cc1f3944fb11288fc921e440f28079904fd049510d4086a246a3233f80d040d07034a036f80d980d2608ab14f583ce219e813f61a6c092a21a810d4286a246a3a33f80d000682034281a501b7c0d6e0366035e83a7c053e155f1f8e431103f9c0ff279e216f6864e4f43a3118188e0624032b032b81d8e078103e901fd00ff40b7f05c301940194e1f2304fd0543809cc1f7603ff27ca8f9ac7db93ee2040c4f8c87ce03f64100108300aef3bb91f50020627b981f9e85020fb082bbc3e7207ec4fb1233f80d747bd63e3a23ba11dc9f2c053b83f3d3eae8cfe034a01b1409009ee83e350690035d0365808ea855442de21628f8d410043e32050203f6213983e909f2c0df48fcf847722bbc3e720fcf494002de90b7891280f9e233f80d2818433d5906900ab9055ec2aa42cd8e6147c5c1f9e850237d306494c14836dd1b768cfe0683819f80d781d620819182e48449dec8324a60a409848dbb42168341c0d782aba0cf40521029281ff909cc0abf3e250694036287ba024046fa43f647bf108da486a3d3a88c603622476823b4375c73dc2b9839781e970f7383f3d3dee1f0a0f7507ec847727bf119fc0690035b036381b2c0476423aa14f80aa8858a05bb212245ab419f80d8a040c423682a3c58f41001083069c20d2006b606c70365808ec847549d8011880aa88b5602c50b76859b01408e614235cda3c7b8514f408c7023b21605210e1a4611dc88ef494005c483d588cfe03480361c08ea84764f4e811843d66040c467fa1a0537a00680034101ae40d820696035f012010abc049204930125016ec85a5057d015510a9285694308018810e6a8736437401ba80df406fe0a7801219089a0a1e0923042c0236811a80aa88afa05bb22b3c2da423b91ffe067e034a01aa40daa040c493ca1a450d0006c40f4e8120124d606113d370b4f04630580845781ef112cc045109b906ba435e233f81a0e067e034a034980a0408ee493c811d508ec8fcf4e6122cd837801fb20aea1e010f081e788326a6e4432641484148c115648f4836f90dc08cfe034101ae81b3e78fa13f479a214f42abe0892269e0cfc8681467f01a081b2c06e005bd274e02de436f80d9879aa0dc00b7a4f2f85bc8f0d879203cb69e34467f01a800d741e393c7d1e4b16ad08ee4327216c00b6243a63ca610320c9a8585473d21ba8393418340c4292212c551dd1434101b8022ac0b7a42de244a0f20c11248cf423b909140916134f067e4342233f80d0a06a0035d01b40f1f42ab9085a1bf709850b7b4df881309155c85ea0b950d9f434101a580dc0115629ef08ee432721a501b7c115605bd216f13c4e048042d5024580cb486713c4308ee4327211e0125c12e24334014a123d206b44e6d0986847721258453436590d988cfe0341019f80d440d770557a7744130c841e08191cde46cb21b3119fc0682033f01a481aee0aae4557a27e8a924756d39bc8d9649fb9d5085bda193917fe06000300830180cb00ebe077d01f341fbe0b7e02e1019440ca80abf3bc308ee4240277990d2884292435053a37c3049408eb069006bf011d9106c158611dc88a642402345d0d001a5608008acf0eed2106009cc1cbc34e10bc7150f04e60ede03fd90cf409fb0ebe277450d0406cc3b9b06a206bb81309085a2aba0b788b7a4edea10b4098486a146a32351d0d000d070342835b81b760d7a0324a75c8557c44a0557476890d288695434b233f80d000682034801ad80d740d96036481a04081889fa023b211d508d4046d0216016d00aa88b76457d053e860b816b4567476200818867e467fa33f80d000690035301ae81b1c0d96035c823b913f4150e423b211d5148c1d7102402235c0928054905bb2155115f42d5a13f41d6e43482349919fc0d07035481af0155c842d042b026d8bc1c10310cfc8cfe035b01ae81b2c0db70557a2de90c92857c0a7d08ee448782698eb1c23b908ec84754235011b008da048043e0a3f59118c1d5d0fcd1bfa0f6309fb0557a10784c341ba81c7e159a166c050039851d3b0ea8075590d289d533a451d3e4ea4236f914ee0cfe035d0aaf85bda36590d988cfe0341019f81aee14e037bf1d3e46df21b8119fc0682035001ad80d7406810e9b040c84772193922ac4abe1b3e92b843411228847724258327423b916f6864e4557a2ab90a90042d0261213010a4a0bb702de22de90b948d9f495c01a080a7c86e0212d0b6709010b7b434a21a5919fc0682035001ae80d020d9f020622abd155c854802169cd78e76873783a0c1d0d0e7f21a513a161a5a1b7c86e0467f01a080d7406810c22040c8e7b873f91b7c86e0467f01a080d740d9f39f911560e7d0b7a8e7c229ec557c455821da16f237c82dee16f68694434b233f80d0406ba06cf82abd275e0a7b0b950b7b46cb21b3119fc0682033f01b381aee0aaf455724ebc0a8c05ca453d840c84e709e68477219390b4005a116ed041e0341035dc557c1729176e130211dc864e4503814100a0a0506075303b7c0ee2078a03e203e5c0fa008f6047d032980caa0abf04fd1cbe8d9c86e900c409bda22d305980e5c9cba83772405cdd941540e59419e80a5086b4434101a881b741bec130d0fa7467d8716d38ea72aa155c8aaf4216829e820643ffc3922098642612726d19fc0d0f0348034dc0d4c0da6023b2303c118e1a3809530b7b433f01b380b9484b602f501031118e0a7a0cd7847685bda3ffc0d408d46467f0341c0cfc06a9036701b480daa06da069306f2437ee85ca423aa11d90ae008c70206212d80852042c02360136418ee0c2617ad0b7b42df014f038c486a046a32351d19fc0d070342819f80d700d2606bd01559155e8570023aa6f24ba3c2619129c0f5742870271cdfcc10b410ae66c216f69c1442b801398388a85be0dfea3ffc0d408d46467f0341c1a2c06a9036a834980c2204754e0121369136e8857114d0b7b47ff870b50d4086a146a32351d19fc0680068381a140cfc06ce06a7035b81b4e0d2606bd01729181e04764a43a107037f45b1a16f689864261270750cfc8684467f01a140d2006b6035d01b4008ec85ca49d8017a82ab470550d9c8cfe0348011d508ec8857020e040c8e020b7b827307004381a8cfe033f06fdc3810130a0d2006b6035d011d927602abe16f69be3467f01b380b948967045787b58df8a33f80cfc1bf704c3225381eae850e03068599cb42435191a8e8d070342834981af4555a16f686a0035d02619176e2abe16f6978145db0649859b041ec23a010854c19073c89d785ca834801ae8aab4169857f44b74257a172a37481b39031024081243a483e30761bb846f321bd90dd00dde0396039f80e7045a611dc867e4340a33f80d040690034b1bc3823b211d5118e45ae08dc279a08009bbe11df0476423aa235cd08c11b411ae6d2a29e008b6422a822b8217a20be091811a2080088ef4a7804598116c9842090d0dcf46eb21ba01bae073503a011698da010ab839621ba00e6a06204da1862183102409c310c6e2464f46e640c4287354737242a40dd00dd70aa7039f81cf66df620b6060a060b85a1c31041e500f3211e924a90cfe0d5d06204310a2f78937410012156899642560219c417c1cb10e5c86e806eb81cd40e7807400310218850c9a864c4335104d864f2193536e419321c6c073c055da2ae90c9a864c42f1017c02eb418c80c6041f224c81b65437401cb0232e6d2219fc1aa60e5c930f46eb837dca784235c497c10011c0c0e36026522aed1574886722db0dcf437721ba01bbc0e5f21670400471b02aed157485400219082f8d9c81881241e873c437401cb01cfc40be0e58071c369114e1081908d708eb116f080105b10b1d072c437401cf09034305c0c145a1e099489964200212b0095a45420e6a86e8037d14f0882d846fd2152553a1cfc874043740375c0e6a072e08280621847721104110c269a0c9c8d67036e0687429442ded1b7c86e0467f01a080d400d9f0d5ea1309130c8e9f44b391a584a70986847722ded0c9c8441044303a7d35ac04c244c32259c129c05ca4367233f80d4c0db7359708ee45bda19390cb49add46df21b89176c0baf067f01a140d2006a60697011d921ac269e16f6864e4333018a8b95c23b91b6e86de467f01a140cfc069406938120108ec84754231116b85bda19390d408d46467f0341c0d9c0dbe06dd819690c9286484315018e82e5419390cb48dbe467f036b81b6e062e0c93064e435021a851a8c8cfe03400341c1b7c0d4e06dd81969134c86650c93098644a71ac385bba192116bc0c6e19dd0b7b44c321309094c096704b31ab1834081a881b3e098644a71a8785bda2619098484a604a7012d4096818010b950c2e09bd08ee423e011e035448a1702942359d0d688680034101a340d2406a235131a9a467f01a801b5c0db704c321925129c18ba0c9c86ce06df04b880cb48b7742de26a150db88dbb436f21a001a0e06850346835181a4e09864253125285bda5f542e542ded0c9086494637869dd080805c00317236bd0db28680034281a440d1c494a16f685ca44a7026190d42868006c794a5822a882f86ff81c40096013ba16f6864e47ff865a93042196f0d22a24fc0942074a0403849510d4086a143512351919fc068003410341c1b7c068806a70369c0d6806cc06dd819210c928c56032d2337c19bc052845bba28580b4c0c0f022484d2847722ded34688816022e051ed19fc06ce02e526158098485e90cd70648822489a685bda36592ef61b3216f6864e4cd4a14d00a6a053603aa02038170e19ad462b0675033f21a104d0e02ddd1b2c86cc467f01a081b7c0dba032d2337c324423b90c9c8671032d236f90dc48cfe03428361c1a5c0aff4463048083272680416ee9a070324233780cb491b108f98dbe86dba36e919fc0682097121ad08d5c23b91b2c86cd467f01a140d2806b508d5848084772193908f019d90ceda33f80d3c06a906df04b880cb48b77436621b350d040685034901a881b7406b504c3213090c9085284337018e4133e0475425c224984dbc365823162dde11dc864e4497028bc23d62dde0c9c8b4f057d867340cb4947c1b7d0516097108ee4327266b80c908cdf0337018e4338604804a3e06948ce086700261466f4b46c35191a0e0d2608ed147c034f01aa4097099b4029421ad10d04069208ed08ee44cf826dd124c04754cd58d26897806de8324a36ed1a0e06bc0aad08ee45bda19391ffe19794c2b0130930a285e9025a82f3c12ce04b602208221808f8064846dba1b711b7486de467f01a000d040685068f01ac81b7c06e606a70369c0d6806cc0693865fd193e197b42d30303c134c8a3e0cbd06728327219690a300a170a510b7742d8133b85bda17290d9c8cfe0348036dc0c929864457d847684db84b885bda2e3c0b900762077f97828c72865990ec40eff31a508ee45bda655108b808bb0403064810db88dbb43400341c0d3806c406a3026193242058145db84a9847722ded0c9c991e420481008080a047a0c90236dd0db88dba46dda1b7919fc068003410341c0d0a069e036101b381b7c069c035801b100d6806cc06a30349c130c84c24c90864ad169c065a4c91014340a508a2e028a84b885bda2ddd324605ca45db82bf90af4858808eb0b7b42df04a9862b84a98324a315cc4fc2ded31561915467f01a801b6e04c24324217a4c3ac19390cfc06940361036f831ec190c0324a639c98841b711b748dbb434001a081a0e06c403660351816ee89864261263f4081884b630ed064e420e0107815fe858242bd2315881d423b90c9c8b4f05a7012010cb48a2f0c73a1b711b748680034101ac00d68050d0a51064846379875832721e6424a886a04350a1a891a8c8cfe034001a081a0e0dbe035801ad00d980dbb03242192518ac620e16f698ab0c3ca2e1830ac09864261217a4096c0bcf0324236dd0db88dba467f01a000d04067e034a01b081b7c06c40366010310838041e0c5902ddd15fe858242bd23158b61423b9169e0b4e0ab40120122888a2f2da30b7b47df810100b80189f436e236ed0d000d07034e035180952261a0c9c86484324a3158311c04a904c321a810d4286a2467f01a000d040dbe035801ad00d98620e0c9c8d37434e21a7519fc06800341036f81ace0d9703588196919be0cde029422ddd169e1436176e094f02ab210b420642ded30ec8b7f2e511744047722ded0c9c86494c322315c18ac0b4f02e521b391b3e8cfe03410357c1acc06960370126985bda19390c908649462b831580b9486ce46cfa33f80d040d960370042dc5bbc3519309a8d07062b036ec324c2ded098497d542f492c4832721a811a8c8cfe0683836f81b76065a4637864882a30aae84970480844b8229c417c1298111e09864269246a8350c1be921540df746fd2375c1bbc072e03a1182a83a111698374039f8873c1ba80e6c30fe0b4c057116f50a66437407158811116985bda1a811a8c8cfe068381b381b76156c0b950c5704a7019252cac261a11dc8b7b432725f6d19fc0690035003598263a8475423b25f550bd20bcf0463033fd0d0286800341037380d2c06e002402249c0928052843390285c32d41b41081886850d090b7b4b9b233f80cfc0694093ca34991a4e8d070342835180dbc5dd62fa207e943da21fd81f4e07fe07fb05f85129c098643502351919fc0d07033f01a501a4c49e62a8a97db467f04c7512ce08af1ef7067e034a049e51a4c8d0706a302619098484a6025b040c847722ded0c9c97740bc085f0d0b4005a10b9922ddd0d9886820351036e8bbac2ded2f4c07e607e783d792a8a9736467f019f82f5884a604c325a2c1a8c8d47423b2341c0d0a041d06dd835e80c9085e80aad040c425b05190098494874ab286a18477219392e2412800b9f219500f62978e467f01a400d740db70a84a11d508ec86484324a15c015f6057e05bba1559092805890b69067e034a049e51a4c8d0706a302619098484a6020622598115e1eea170c5ca216f68f9703e8046a51acc86b4467f01a080d9c06a206dd017292e66130a16f685be05bf02dfc2ed4176247c7a46a518ae166f0d6908ee4327216800b4207e445bba315c2cde1b3216f6864e4ba303d792ca6894e02b8026192d1606a046a32351d08ea8cfe068381a140d700dbe06dd835e80c9086494315017680cb48556431c010b02a4c315c0c928db7436f233f80d0a067e034a16d48b9425cd919fc067e034a049e51a4e97132a3d0b7b46db84c750bd2192211dc8b7b4327216800b4207ee07f302ddd0b9493f71b2d0b7b4b8da33f80d200db70ab6017291b3e86d0434101a140d2c068424f30b7b433f01a500d9c127942e52349d2ad886850dbd06c84364a33f80d000690067f81a5493cc2b980c2c187616f6893f025001e280f22079403cc81e711e3c84c1435021a891a8c8cfe03410341c0d980d2606dd811d90c9288c6062b02bec25c42dde081884a6020e01ec41ecc15970f6908ee45bda1028102c045c077b83bfc1dae876a4783211d90d208d274b45a33f80d0a094e036701b782a3c172a2da623ba118c11da1a4e49e60d2810760327236f80dcc06720cb508ef45b782b1d0aca891f0b5d0bc6096106820d0308ee43272141809a23d5e0b6045120c6413b22d5423be0c28064017cd05b016ef067e467fa33f80d000690068f933b84fd013f83d5423b9092804754693a1a140dbc192611de8ac742b2a247cb4c411a1091c091e24850c9e4313018a0276410010e6a8736437401ba81b9e070a0aa3882f82762275d08c204a52d1b0c9e45b7833582d7426b9115e133a0800853803f105949248892231c7d168b08ed046108ed0d264683835184c34233c417c32790c2c0614248f0400422702bbc0c428736473721ce10dd40dd706ef01c280de406f60a7ca22d912bc085e10ff09ae4abe0621873f0cc78b2c09cf8341036e8324c2338b15c567c663c100114dc0538030695b38477a3279089c0aef0310a1cd50e6c86e8037501be81c7e14f042d1016902b3410e420641468243419d8533442286a341ce11bbc1bda0938592208008a6e029c05658200253910844056c0acb0b5616f5124a099d0de7116d0b7b4327210e82a1c15574348a1a491a4c8d27434001a081a0e068506d781b300d7806de05bd22abd0c92866602ed062e857781138187c89ae44dd84ce85730185061f4227c91fc2bbc089c159a089c26ba193c95ca0ae2214b82c3285d20603818181d7e0efb0255013550e1295810e15060d0b0a23e381f6c07e22c21160e03f281f200fd004aa0af1100f8477a32792bfc8509075381dc81f4c04aa026aa1c250e1486e803750373c0e580e072bf915fa025515fb8977117f8af895e78200223bd08880446024281d90135c900f484307098200223bd08bc08bf048381e08201e89d6473f21ba0388432792bc2862603140560c4ebc56bc73f456b90dd00dcf057784bb8132c8e074382256790dd40dd70385039b8135e8c3e444f01854ad6c39f90e8086e806eb838181bac55f6080084a204a30251c0992860d2b6b060d0287012a82b748736437501c28a7cc13391bac8dd71c1f0ae60c4309d64533228d84e7c46b439ac14382b60381e15de044e2489073648c084d5837401c24a7cc10011b9e072c0417a17590a82063502f221cc10dd40e070264a217c4cb41504563c2d5c8d6438191c0e86e80375038380e1404ce09ab0b7b423b21a411a4c8d27467f0341c0d0a06ce035e01b780b948aae42f4064883962397d0dd00dde070301bb8abec1c410e2286e803750373c1c0e12ee132d11810e6d150e0a90847585bd216f1259612e4467f12ab85bd255a02de41a400d6c0d96023b214f915f42dea16f6864e46230311c647c2d3c169c4b8a091211960d0035ba0e6a8736473721ba00dd40dd7038701c441cf604ec464b219004e7c55382eb45550155c9524155f06ba46bba33f80d040694036614f5839621cb90dd00dd7039a81d00201e30fe12bc089e135f08ee45bda17290d9c8d9e46cfa1b4119fc0680034101a140d2006b6035d01ae40d2c0684023b211d524f214f742b8815c0276005564216010310a928462046b848085bda3ee80fc2172a08ec8475420e810b0206430fd21544cd216f6864842f4817a09b1c15c42a1c14e0435d235dd0d788cfe03410341c0d2806cc069314f5833f21a0519fc0682034b14f7834801ad80d740d96023b22abd16f48afa276105320a7821be90dd00735057781834185e30fe089c060d135f069006cb04c505bd423b909c214c30a5c84808477a1274093c121a0df486fc437401bb40e120708026709ae893c9487898f06948200220bd222821fe08c412020ae24b061bcc86f5437401bb41cfc0e2f28d908ee432721309298606a14351235190900868003410341c0d6006b40366034980a5084754286a12500cd02dde09c004e11ead08ee426121a891a8c8682068381ad01a4c052842440476847721384098486a14351235190d00068206838363c0d6806cc0693014a108ea9279050b812500b788b7742b88b56821084d4820021bc428f251ae11dc8b7b498ea33f80cfc069403730103109008462023b21a491a4c936343410341c0bd00bce03660351816ee84c242d5014800ce44512081885480557215590ae214fa26ae100217fc85d649120e668231011b0206433f80d2011da089c26be107e21fe28e404ce09ad04864663a18f80b6c33ba11de845602432144014cc89ba09a9100f14cd0400437881c2410fe8421135f0e1646eb871286bb21af11af48680068381a140d380d2606a3931a847722ded0c9c93f6455f8508c286c06484324a4d580bd205e8031d0179818de1363023b211d5263a845c09b4833f80cfc0d7b036001b201b7c040c4214850ed11ee06522807064e42af045112062066626f106dc46dda1b790d000d07034281a701adc0d46035e0349c284e11da0dd0379a0e1486ea1bcf0b7b49d8015590bd44c6611dc864e447f83b7c11ec08fa06530195428068db7436e236e91b7686de467f01a000d040d07034281b201adc0d8f036601af01a4e0b5605bba4ebc08ec85b449d802a382ab42ded0c90864942f4817a00c5c9363036ca11d90d0a136903470465867f06ce87ff83cfc1e9c07a903d003d3d0f4a0f4643a681e900ed4049c09f4215c497e423b911de8c9e457784eb51b6e86dc46dd236ed0dbc8cfe034001a081a0e0685034a035b81b1e06cc035e0349c08ec847549d801559151c12c847a3a118809008492024a0235816ee8f3e45ab21990276a8c870663a39f90e8486e806ef01c401ccc0dfa05ff21219177c0bbb2647137d499a22eec0dd00e6617fd041d0a7d057002a28aae85bda19390c9086494637017a00c740c760637818a427308570055721ae91aee8cfe0341036f80d98065a43330b7a89ca24df519fc0664262b067e0364036f811dc8b7b4327213f80c9086494637017a40bd0063a063b031bc0c52065a43320199826fa936309bc2117023b43d380f400f3e47a324ce87a3c4d8c08ec847549b48103108d405b405bba365d0d9886800341035b81aee053e0aad041c020e813050aac8d4743428d7a8348a34990d000d07034e035180d7804c24260a155909c2041e0953085f12f508ee45bda203c08040405023e0127009fc064842f4018e818ec134102ab214f90d6c8d6e467f01a001a3c0691267706ba435e233f81a0e0d1e06930237823ac4cd10dd00e6605ff22ef817744cb2193c8e7e03a30403c198e861602da828d8677423bd0e2007350990a1d091bbc0dfa0991822b824342878119c13ba193c900f243f0dbe467f01a401a6e06a0023b213090982841c027084a986d7062e887905bc83242192518de0c560cb5040043962397d0dd00dde06f3038180ddc08b642652459c4cb4403c817c1cb11cbe86e806ef11d9864f2301c0c0830fa11dc8b7b427f04b24155c8aaf42f4029dc0c9092c8436f211700d0a0d2708ed0400443d11dc870321c110dd00dd70396039f81cdc100f21cf05a902d4023b90c9c869406df10948334865a85470aae832721b391b3e8cfe0341036580dc04b3a0c9c86ba46bba33f80d040dbe036602de90b7885a820750b7a486385bc894d864e85bda15200bd0040c4324219f919fc36de155c8aaf42a4029dc206429d8557c29d894f43279177e066a0c6d08ee432721b391b3e8cfe0341036580d2c06e005bd216f10b5205a821290690035d0365808ea855448e902de90b78842c0879215250d2a86800d73064e433d02abd0d748d77435e233f80d040d0706df01b301b760b7a42de219210b5042de2448175a0b6a33ba240e403e0a420a4605270455923f80dbe4371233f80d0a06900697127986cb21b3119fc0682033f01a500d2408ee423b211d5118c08c724c5072c439721ba01bae073c03a0123085df85d6872721ba039e4114808d448020900865a4286828bc294448d035042818228c45260818846a09010857098508d608eb04c9426f212a8266c48e4663c1464146e048644e7823382764217c5f342ded0940493608ca11da190c175a0d0436ea0d9a86850d6b0b7b449f825f83c2430bc15cc30fa0dd038fa198e85d648ef87408911056583768e2f85730ace860b92088376872082d60491871b21ba00e580e7e08079175824321d091bbc37ea0dd00dcf105f0cfe0d290400421201094277432790c9a864c4318105382590f86864f233980cea16420dc0455a236c1c160b6a2b7a14fc46360dd01cb2210c403e0c428e3f437507368663a185861fc421839e433f81b7c455a19fc069008eb092f4517865a8477a12600932299a22ac2dea11de848d02480a66864f219350c98907a462f833980e5c8cc746eb87408633064d834a04808477a32790b440b47160f08ee434a01a6423ae12020cfc8681467f01a081acc06e023c70976032009ef830684d58294233f86b34103119fc19fa1b2e86801b8f0c2e0613897b832d2423c6cb41a810d448cfe0341036f80d6811560a510fff076b217f077f4375c39741e250c821e4210ec20be095a175a0d001a461c0c06ee229d0b66125f06a4035491c1821a821bc206416f116cc4716193c872c43972419d0dd00dd7039e01d000c98864d431f104685bd243442de441e8310419002eb4265c26cc31ec67741cd51cdc86e806eb839f81cf642060c428620430510358376873e8326a13b11cf486ea0e2308ee432722858142e43060dd01d1a0c6819b2142c14a20d00353a11dc864e428201414294425382e5432790c140c1702eb2331d0b6a45f20c9c8668066789a7855da2ae914fe0a960bad0e36438ea1ba00dda0e7e039f10818200221ec10ee20be0d6814a20a942ada23001cd611dc864e424a02d9c08ea865a4847869085e305d68477245dc32741ba838541ba0391442ad22a6265a0a98175a0c840c2719dd050c0cd30b7b429b057a85a702d3c860c38d90e3886e806eb839f81cdc45a6157690b602a0082f867f06908236840c846384768310a40d0310421188ae41278089a22da0b340a7e157704004855a265922b6055c4212810c4417c1001152c0a9702eb212b8417c19390cf006790cb5040044ab825580bac8977105f04004855a2659097404ac105f0400421f010f0417c1670868435dc55742ded0c9c85c205c3065a85bda3ffc14ce053403aa01d581dcc077403c701f180fb20fb703ee01f791f7e07e0024e043982224911d05bd216f122440554435d21af119fc0d07034a03498879427e809fc07a142fe0fc6888d0400836621a081aee155220448e5f46ef021ec10ee06ee105f0dcf437406f18200213980aa886ba46bba1af119fc0682068381a500d980d2605bd216f121e489fa027f01e851f8c887a043b033ec105e8dcf46eb21bb90dd00dd706ef01cd40e800e5f21cf08ee423b211d509120494090108ee432722d980b64048042d5065a82ba902f8327219e00cf2065a46df233f80d7415521b9e8dd6437721ba01bae0dde039a81d001cbe40be121e120217de0be70bad0e5f0bad100a105f05b2218b06ee480b8373d1bac86e806eb81cf00e8042060dd01bea0b6205b00477219390b5205a80240219691a5c86850dc5044a090d064e44fd842390c908666066f065a855d22aed0a9c420a1c0c07350310a18812156899642f082f7c2eb4139426541ba039ac1cd51cdc86e806eb81cb01cfc0e7b20e308ee432721ae91aee8cfe034101a501b7c06cc084902de90b788b4f05a70120116ce196a11dc8936049b8480867f0dbe84fd82a9d0c9286bc46838dbb836221a006cbc1a0036241ba073f419350c98863120a30a7f0bad0c9e4326a193118be063108210cc788380c9e8326a19310c6241260a508516090104864417a37dd1bae375a209e327a0e6a8e6e43740375c1cfc0e7b0326a193118be414e193c872c439721ba01bae0735039e01d000c3c864d43262317c826c32790e6a8e6e43740375c0e580e7e073d9048831f0cc7863f8be6863f85d6830505d683262413019cc331e0c9a864c462f02f782eb41935208a066a198f064d432622efc18f6175a0df48df743740375c0e6a072e0816062182d8065a85332287c663c1a000d882bfe0c28175a193c860a060b901b82b80568845384868310a40b031041bb438ec1850193c85d6430481858663c1858182e331e144e04b209b904e0203305f802fa05d6864f218850c408c16030601759184e331e144e04b209b30dde1cbf08ee43e303e58081884804340a1a0834b4327919ee0cfa198f082f472fa3778377423b90c9c867e4340a33f80d040d5f034b014350ca41202

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17632 21727 == neg 1 ||| pos 8 ||| neg 12 ||| pos 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| pos 52 ||| neg 71 ||| neg 72 ||| pos 76 ||| neg 90 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 113 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 8 ||| neg 12 ||| pos 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| pos 52 ||| neg 71 ||| neg 72 ||| pos 76 ||| neg 90 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 113) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17632 21727 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 36 1 [37, 38, 52] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 57 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 4 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 8 ||| neg 12 ||| pos 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| pos 52 ||| neg 71 ||| neg 72 ||| pos 76 ||| neg 90 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 113)) (b1 : f 1 = true) (b8 : f 8 = false) (b12 : f 12 = true) (b26 : f 26 = false) (b32 : f 32 = true) (b36 : f 36 = true) (b48 : f 48 = true) (b52 : f 52 = false) (b71 : f 71 = true) (b72 : f 72 = true) (b76 : f 76 = false) (b90 : f 90 = true) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = true) (b113 : f 113 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 16, 25, 52, 65, 73, 97, 104, 143, 145, 152, 181, 193, 205, 207, 227] := by
    by_contra hno
    have : (neg 1 ||| pos 8 ||| neg 12 ||| pos 26 ||| neg 32 ||| neg 36 ||| neg 48 ||| pos 52 ||| neg 71 ||| neg 72 ||| pos 76 ||| neg 90 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 113).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 52/2=26 by decide, show 52%2=0 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 104/2=52 by decide, show 104%2=0 by decide] at ek; simp [b52] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 227/2=113 by decide, show 227%2=1 by decide] at ek; simp [b113] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b1 : CertH5.Sinz.extAssign p w 1 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b26 : CertH5.Sinz.extAssign p w 26 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, true, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b52 : CertH5.Sinz.extAssign p w 52 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (52 : Nat) = CertH5.slot 51 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, true, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b71 : CertH5.Sinz.extAssign p w 71 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b113 : CertH5.Sinz.extAssign p w 113 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (113 : Nat) = CertH5.slot 48 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b1 b8 b12 b26 b32 b36 b48 b52 b71 b72 b76 b90 b96 b102 b103 b113
